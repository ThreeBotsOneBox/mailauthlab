'use strict';
// MailAuthLab Change Review r5: offline before/after diff for SPF, DKIM and DMARC TXT values.
// No network, storage or analytics. All output is written with textContent.
// r2 fixes the REVIEW-003 blockers: strict SPF syntax (dual CIDR, full ip4/ip6, junk between quoted chunks),
// lookup budget on the evaluated path, case-sensitive DKIM tags with key length checks, no "activated" claim,
// DMARC deletion vs incomplete paste, published vs t=y applied policy, suppressed conclusions on unusable input,
// and a rollback line that points to a DNS export, never to this note.
// r3 fixes the REVIEW-004 failures: SPF effective warnings are conditional when the record has errors, every SPF
// mechanism occurrence is kept with first-match shadowing, DKIM t= flags are compared whole in both directions,
// and rua/ruf local-part case is kept with case-only spelling changes flagged.
// r5 limits SPF result descriptions to the first mechanism and conditional catch-all.
// Later edits are textual because overlapping prefixes and DNS matches can hide them.
const MAX=4096;
const LOOKUP_MECHS=['include','a','mx','ptr','exists'];
const LOOKUP_LIMIT=10;
const QUAL={'+':'Pass','-':'Fail','~':'Softfail','?':'Neutral'};
const STRENGTH={none:0,quarantine:1,reject:2};
const POLICY_WORDS={none:'no special handling (monitoring only)',quarantine:'suspicious treatment (often the spam folder)',reject:'rejection'};
const ONE_LEVEL_DOWN={reject:'quarantine',quarantine:'none',none:'none'};
// RFC 9989 DMARC tags (obsoletes RFC 7489). pct, rf and ri were removed; t, np and psd were added.
const DMARC_TAGS=['v','p','sp','np','psd','t','adkim','aspf','rua','ruf','fo'];
const DMARC_LEGACY=['pct','rf','ri'];
const DKIM_TAGS=['v','h','k','n','p','s','t','g'];
const ED25519_KEY_BYTES=32;
const CIDR4_MAX=32,CIDR6_MAX=128;
const ROLLBACK='Rollback: this note is a summary, not a backup. Keys are abbreviated and other TXT records at the same names are not included. Before editing, export the current DNS records at every name you change (the full record set and its TTL) from your DNS provider and keep that export. To roll back, restore from the export, then wait at least the old TTL before judging results.';

// ---------- input splitting ----------
// Returns {present, del, recs, problems}. "DELETE" alone in a box means the record is to be removed.
function splitRecords(text){
 const res={present:false,del:false,recs:[],problems:[]};
 const raw=String(text||'').trim();
 if(!raw)return res;
 if(/^DELETE$/i.test(raw)){res.del=true;return res}
 res.present=true;
 for(let line of raw.split(/\r?\n/)){
  line=line.trim();
  if(!line)continue;
  // tolerate a pasted zone-file line: name [ttl] [IN] TXT "..."
  line=line.replace(/^\S+\s+(?:\d+\s+)?(?:IN\s+)?TXT\s+(?=")/i,'');
  if(line.startsWith('"')){
   // quoted chunks only: anything between or after them is junk, never silently dropped
   if(!/^"(?:[^"\\]|\\.)*"(?:\s*"(?:[^"\\]|\\.)*")*$/.test(line)){
    res.problems.push('"'+short(line)+'" has text outside the quotes or an unclosed quote. A TXT value in quoted chunks may only contain the chunks and spaces between them. This line was not analysed.');
    continue;
   }
   line=line.match(/"((?:[^"\\]|\\.)*)"/g).map(p=>p.slice(1,-1).replace(/\\(.)/g,'$1')).join('');
  }
  res.recs.push(line);
 }
 return res;
}
function tagList(rec,caseSensitive){
 const tags=new Map(),order=[],problems=[];
 for(const piece of rec.split(';')){
  const t=piece.trim();
  if(!t)continue;
  const m=t.match(/^([a-zA-Z][a-zA-Z0-9_]*)\s*=\s*(.*)$/s);
  if(!m){problems.push('"'+short(t)+'" is not tag=value.');continue}
  const key=caseSensitive?m[1]:m[1].toLowerCase(),val=m[2].trim();
  if(tags.has(key)){problems.push('Tag '+key+' appears more than once. The record is invalid.');continue}
  tags.set(key,val);order.push(key);
 }
 return {tags,order,problems};
}

// ---------- SPF ----------
// domain-spec (RFC 7208 §7.1): labels ending in "." toplabel, or a macro. Toplabel is not all digits.
function validDomain(d){
 if(!d||/[\s:/]/.test(d)||/^\.|\.\./.test(d))return false;
 if(/%\{[^}]*\}/.test(d))return true;
 const labels=d.replace(/\.$/,'').split('.');
 const top=labels[labels.length-1];
 return labels.length>1&&/^[a-zA-Z0-9](?:[a-zA-Z0-9-]*[a-zA-Z0-9])?$/.test(top)&&/[a-zA-Z]/.test(top);
}
function validIP4Addr(s){return /^(?:(?:25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)\.){3}(?:25[0-5]|2[0-4]\d|1\d\d|[1-9]?\d)$/.test(s)}
function validIP6Addr(s){
 const halves=s.split('::');
 if(halves.length>2)return false;
 const head=halves[0]===''?[]:halves[0].split(':'),tail=halves.length===2&&halves[1]!==''?halves[1].split(':'):[];
 const all=[...head,...tail];
 let count=all.length;
 for(let i=0;i<all.length;i++){
  const g=all[i];
  if(g.includes('.')){
   if(i!==all.length-1||(halves.length===2&&!tail.length)||!validIP4Addr(g))return false; // embedded IPv4 only as the final part
   count++;
  }else if(!/^[0-9a-fA-F]{1,4}$/.test(g))return false;
 }
 return halves.length===2?count<=7:count===8;
}
function cidrOK(v,max){return v===undefined||(/^(0|[1-9]\d*)$/.test(v)&&+v<=max)}
function validIP4(arg){
 const m=arg.match(/^:([^/]+)(?:\/(\d+))?$/);
 return !!m&&validIP4Addr(m[1])&&cidrOK(m[2],CIDR4_MAX);
}
function validIP6(arg){
 const m=arg.match(/^:([^/]+)(?:\/(\d+))?$/);
 return !!m&&validIP6Addr(m[1])&&cidrOK(m[2],CIDR6_MAX);
}
// a and mx: [:domain][/ip4-cidr][//ip6-cidr], both bounds enforced (RFC 7208 §5.3, §5.4)
function validDualCidr(arg){
 const m=arg.match(/^(?::([^/]*))?(?:\/(\d+))?(?:\/\/(\d+))?$/);
 return !!m&&(m[1]===undefined||validDomain(m[1]))&&cidrOK(m[2],CIDR4_MAX)&&cidrOK(m[3],CIDR6_MAX);
}
function parseSPF(text){
 const s=splitRecords(text);
 const r={present:s.present,del:s.del,usable:false,errors:[],warnings:[],notes:[],terms:[],after:[],redirect:null,exp:null,all:null,lookups:0,cut:null};
 if(!r.present)return r;
 s.problems.forEach(p=>r.errors.push(p));
 const spf=s.recs.filter(x=>/^v=spf1(\s|$)/i.test(x));
 s.recs.filter(x=>!/^v=spf1(\s|$)/i.test(x)).forEach(x=>{
  if(/^v=spf/i.test(x))r.errors.push('"'+short(x)+'" is not a valid SPF version. It must start with exactly v=spf1.');
  else r.notes.push('Ignored a non-SPF line: "'+short(x)+'".');
 });
 if(s.problems.length)return r;
 if(!spf.length){r.errors.push('No v=spf1 record found.');return r}
 if(spf.length>1){r.errors.push(spf.length+' SPF records. Receivers return permerror when more than one v=spf1 record exists (RFC 7208 §4.5), so SPF passes for no sender. Merge them into one record.');return r}
 const rec=spf[0];
 if(rec.length>MAX){r.errors.push('Record longer than '+MAX+' characters. Not analysed.');return r}
 if(rec.length>450)r.warnings.push('Record is '+rec.length+' characters. RFC 7208 §3.4 suggests staying under about 450 so DNS answers fit in UDP.');
 const parts=rec.split(/\s+/).slice(1);
 // Effective warnings (what receivers would do) are stored as [if usable, if the record has errors].
 // A record with errors is permerror as a whole, so its warnings must only say what would happen once fixed.
 const eff=[];
 let syntax=0;
 for(const term of parts){
  const mod=term.match(/^([a-zA-Z][a-zA-Z0-9_.-]*)=(.*)$/);
  if(mod){
   const name=mod[1].toLowerCase();
   if(name==='redirect'||name==='exp'){
    if(r[name]!==null){r.errors.push('More than one '+name+'= modifier. Receivers return permerror (RFC 7208 §6).');syntax++}
    else if(!validDomain(mod[2])){r.errors.push('"'+short(term)+'": '+name+'= needs a domain.');syntax++}
    else r[name]=mod[2].toLowerCase();
   }else r.notes.push('Unknown modifier '+short(term)+' is ignored by receivers.');
   continue;
  }
  const m=term.match(/^([+?~-]?)([a-zA-Z0-9]+)(.*)$/);
  const name=m?m[2].toLowerCase():'';
  const arg=m?m[3]:'';
  let bad=null;
  if(!m||!['all','include','a','mx','ptr','ip4','ip6','exists'].includes(name))bad='Unrecognised term "'+short(term)+'".';
  else if(name==='all'&&arg)bad='"'+short(term)+'": all takes no value.';
  else if((name==='include'||name==='exists')&&!(arg.startsWith(':')&&validDomain(arg.slice(1))))bad='"'+short(term)+'": '+name+' needs a domain, e.g. '+name+':example.com.';
  else if((name==='a'||name==='mx')&&!validDualCidr(arg))bad='"'+short(term)+'" is not valid '+name+' syntax. The form is '+name+'[:domain][/0-32][//0-128].';
  else if(name==='ptr'&&arg&&!(arg.startsWith(':')&&validDomain(arg.slice(1))))bad='"'+short(term)+'" is not valid ptr syntax.';
  else if(name==='ip4'&&!validIP4(arg))bad='"'+short(term)+'" is not a valid IPv4 address or CIDR range (four numbers 0-255 without leading zeros, optional /0-32).';
  else if(name==='ip6'&&!validIP6(arg))bad='"'+short(term)+'" is not a valid IPv6 address or CIDR range (eight groups, or fewer with one ::, optional /0-128).';
  if(bad){r.errors.push(bad+' Any syntax error makes receivers return permerror for the whole record (RFC 7208 §4.6).');syntax++;continue}
  const q=m[1]||'+';
  const key=(name+arg).toLowerCase();
  if(r.all!==null){r.after.push(term);eff.push(['"'+short(term)+'" comes after all and is never reached.','"'+short(term)+'" comes after all, so it would never be reached even once the errors are fixed.']);continue}
  if(name==='ptr')r.warnings.push('ptr is slow and discouraged (RFC 7208 §5.5). Prefer ip4, ip6, a or include.');
  // Every occurrence is kept in order. A later identical mechanism is shadowed: the first match wins (RFC 7208 §4.6.2).
  const first=r.terms.find(x=>x.key===key);
  const cov=covering(r);
  const t={q,name,key,raw:term,past:r.cut!==null,shadow:!!first,dead:cov?cov.join(' and '):null};
  if(t.dead&&!first)eff.push(['"'+short(term)+'" is never reached: the earlier '+t.dead+' together match every IPv4 and IPv6 sender, and the first match wins (RFC 7208 §4.6.2).',
   '"'+short(term)+'" comes after '+t.dead+', which together match every sender, so it would never be reached even once the errors are fixed.']);
  if(first){
   const tail=first===r.terms[0]&&first.q!==q?' For this duplicate, the '+QUAL[q]+' qualifier here has no effect.':'';
   eff.push(['"'+short(term)+'" repeats an earlier '+short(first.raw)+' and is shadowed. The first match wins (RFC 7208 §4.6.2), so this later copy never decides a result.'+tail,
    '"'+short(term)+'" repeats an earlier '+short(first.raw)+'. Once the errors are fixed it would be shadowed, because the first match wins (RFC 7208 §4.6.2).']);
  }
  if(LOOKUP_MECHS.includes(name)){r.lookups++;if(r.lookups===LOOKUP_LIMIT+1){r.cut=term;t.past=true}}
  r.terms.push(t);
  if(name==='all'){r.all=q;r.allTerm=t;if(q==='+'&&!t.dead)eff.push(plusAll(r,t,syntax))}
 }
 if(r.redirect!==null){
  if(r.all!==null)r.notes.push('redirect='+r.redirect+' is ignored because the record has an all mechanism.');
  else{r.lookups++;if(r.lookups===LOOKUP_LIMIT+1)r.cut='redirect='+r.redirect}
 }
 if(r.cut!==null)eff.push(['Possible lookup-limit failure: '+r.lookups+' top-level DNS-lookup terms. Receivers count lookups while evaluating left to right and stop at the first match (RFC 7208 §4.6.4). A sender matched before lookup term 11 ('+short(r.cut)+') gets that result. A sender that reaches it gets permerror. Any later term sits past the lookup limit. Nested includes also count, so the limit may be reached earlier.',
  'Once the errors are fixed, this record would still risk a lookup-limit failure: '+r.lookups+' top-level DNS-lookup terms, with lookup term 11 at '+short(r.cut)+' (RFC 7208 §4.6.4).']);
 r.usable=syntax===0&&r.errors.length===0;
 if(!r.cut&&!covering(r)&&r.all===null&&r.redirect===null)r.notes.push(r.usable?'No all or redirect at the end. Senders that match nothing get Neutral, which protects nothing.':'No all or redirect at the end. Once the errors are fixed, senders that match nothing would get Neutral.');
 for(const e of eff)r.warnings.push(pickEff(r,e));
 return r;
}
function pickEff(r,e){return r.usable?e[0]:e[1]}
// Earlier reachable ip4 /0 and ip6 /0 terms match every sender, so nothing after them is reached. Returns their text or null.
function covering(r){
 const live=r.terms.filter(x=>!x.shadow&&!x.past&&!x.dead);
 const v4=live.find(x=>/^ip4:[^/]+\/0$/.test(x.key)),v6=live.find(x=>/^ip6:[^/]+\/0$/.test(x.key));
 return v4&&v6?[v4.raw,v6.raw]:null;
}
// +all warning, judged at the point where +all sits: only senders that reach it pass (RFC 7208 §4.6.2, §4.6.4).
function plusAll(r,t,syntaxBefore){
 if(t.past)return ['+all sits past the 10-lookup limit (lookup term 11 is '+short(r.cut)+'), so a sender that reaches it gets permerror before +all applies. This page does not give +all a verdict here. Bring the lookup count to 10 or fewer, then review again.',
  'Once the errors are fixed, +all would still sit past the 10-lookup limit (lookup term 11 is '+short(r.cut)+'), so a sender that reaches it would get permerror. Today the record is permerror.'];
 const earlier=r.terms.filter(x=>x!==t&&!x.shadow);
 if(!earlier.length&&!syntaxBefore)return ['+all gives Pass to every server on the internet. Anyone can send as this domain.','Once the errors are fixed, +all would give Pass to every server on the internet, so anyone could send as this domain. Today the record is permerror.'];
 return ['+all gives Pass only to a sender that reaches it. Earlier matches decide first (RFC 7208 §4.6.2).',
  'Once the errors are fixed, +all would give Pass to any sender that reaches it (not matched by an earlier term). Today the record is permerror.'];
}
// Compare first occurrences by spelling. Earlier mechanisms can still match.
function deciding(r){const m=new Map();for(const t of r.terms)if(!m.has(t.key))m.set(t.key,t);return m}
function shadowCopies(r,key){return r.terms.filter(t=>t.key===key&&t.shadow).map(t=>t.raw)}
function effAll(r){
 if(r.allTerm&&r.allTerm.dead)return 'nothing (the all term is never reached after '+r.allTerm.dead+')';
 if(r.cut!==null)return 'permerror (the 10-lookup limit is reached before the end)';
 return r.all?QUAL[r.all]:(r.redirect?'whatever redirect='+r.redirect+' decides':'Neutral (no all)');
}
function diffSPF(a,b){
 const out=[];
 if(b.del){out.push(['chg','SPF record deleted. Receivers find no SPF policy at this name (result: none), so DMARC can pass only through DKIM. SPF is not inherited from parent domains.']);return out}
 if(!b.usable){out.push(['err','No effective comparison: receivers return permerror for the proposed SPF value because of the errors above, so SPF passes for no sender. Fix them first.']);return out}
 let base=a;
 if(a.present&&!a.usable){out.push(['chg','The current SPF value is unusable (errors above, permerror today), so the proposed record effectively replaces a broken one.']);base=null}
 else if(!a.present){out.push(['chg','New SPF record added. The current box is empty, so this assumes no SPF record is published now.']);base=null}
 if(base){
  const am=deciding(base),bm=deciding(b);
  for(const t of bm.values())if(!am.has(t.key)&&t.name!=='all')out.push(['chg','Added '+t.raw+(t===b.terms[0]?': '+describeTerm(t):' (text only)')+'.']);
  for(const t of am.values())if(!bm.has(t.key)&&t.name!=='all')out.push(['chg','Removed '+t.raw+' (text only).']);
  for(const t of bm.values()){
   const old=am.get(t.key);
   if(!old||t.name==='all')continue;
   const first=old===base.terms[0]&&t===b.terms[0];
   const sa=shadowCopies(base,t.key),sb=shadowCopies(b,t.key);
   if(old.q!==t.q){
    const edit='Text edit: '+old.raw+' → '+t.raw+'.';
    out.push(['chg',first&&!sa.length&&!sb.length?t.key+' qualifier changed from '+QUAL[old.q]+' to '+QUAL[t.q]+'.':edit]);
   }
   if(sa.join(' ')!==sb.join(' ')){
    const safe=first&&old.q===t.q&&!LOOKUP_MECHS.includes(t.name);
    out.push([safe?'info':'chg','Shadowed copies of '+t.key+': '+(sa.join(' ')||'none')+' → '+(sb.join(' ')||'none')+(safe?'. This alone changes no SPF result.':' (text only).')]);
   }
  }
  const limited=base.cut||b.cut||covering(base)||covering(b);
  if(limited){
   if(base.all!==b.all)out.push(['chg','Text edit: catch-all '+(base.allTerm?.raw||'none')+' → '+(b.allTerm?.raw||'none')+'.']);
  }else if(effAll(base)!==effAll(b)){
   const why=base.all&&b.all?(STRICT_ALL[b.all]>STRICT_ALL[base.all]?' Stricter.':' Looser.'):'';
   out.push(['chg','Catch-all changed: if reached, from '+effAll(base)+' to '+effAll(b)+'.'+why]);
  }
  if(base.redirect!==b.redirect)out.push(['chg','redirect changed from '+(base.redirect||'none')+' to '+(b.redirect||'none')+'.']);
  if(base.after.join(' ')!==b.after.join(' '))out.push(['chg','Text after all: '+(base.after.join(' ')||'none')+' → '+(b.after.join(' ')||'none')+'.']);
  const common=r=>r.terms.filter(t=>am.has(t.key)&&bm.has(t.key)).map(t=>t.key).join(' ');
  const order=m=>[...m.keys()].filter(k=>am.has(k)&&bm.has(k)).join(" ");
  const sameCounts=[...am.keys()].every(k=>!bm.has(k)||shadowCopies(base,k).length===shadowCopies(b,k).length);
  if(order(am)!==order(bm)||(sameCounts&&common(base)!==common(b)))
   out.push(['chg','Order of existing mechanisms changed (text only).']);
  if(base.lookups!==b.lookups){
   const d=b.lookups-base.lookups;
   out.push(['chg','DNS-lookup terms (top level only, nested includes not counted): '+base.lookups+' → '+b.lookups+' ('+(d>=0?'+':'')+d+') of '+LOOKUP_LIMIT+' allowed.']);
  }else out.push(['info','DNS-lookup terms unchanged at '+b.lookups+' of '+LOOKUP_LIMIT+' (top level only, nested includes not counted).']);
 }else{
  out.push(['chg','Published terms (text only): '+[...b.terms.map(t=>t.raw),...b.after].join(' ')+'.']);
  if(b.redirect)out.push(['chg','Published redirect='+b.redirect+'.']);
  out.push(['chg','DNS-lookup terms (top level only, nested includes not counted): '+b.lookups+' of '+LOOKUP_LIMIT+' allowed.']);
 }
 return out;
}
const STRICT_ALL={'+':0,'?':1,'~':2,'-':3};
function describeTerm(t){
 const v=t.key.slice(t.name.length).replace(/^:/,'');
 const res=QUAL[t.q];
 const w={include:'servers that '+v+' authorises get '+res,ip4:'IPv4 '+v+' gets '+res,ip6:'IPv6 '+v+' gets '+res,a:'the A/AAAA addresses of '+(v||'this domain')+' get '+res,mx:'the mail servers of '+(v||'this domain')+' get '+res,ptr:'servers whose reverse DNS ends in '+(v||'this domain')+' get '+res,exists:res+' if '+v+' resolves'};
 return w[t.name]||t.name;
}

// ---------- DKIM ----------
function b64Bytes(p){ // decoded length, or -1 if p is not canonical base64
 if(!p||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(p))return -1;
 return p.length/4*3-(p.endsWith('==')?2:p.endsWith('=')?1:0);
}
function parseDKIM(text){
 const s=splitRecords(text);
 const r={present:s.present,del:s.del,usable:false,errors:[],warnings:[],notes:[],tags:new Map()};
 if(!r.present)return r;
 s.problems.forEach(p=>r.errors.push(p));
 if(s.problems.length)return r;
 if(s.recs.length>1){r.errors.push(s.recs.length+' TXT records at one selector. A verifier may use any one of them, so results are unpredictable. Keep one.');return r}
 const rec=s.recs[0];
 if(rec.length>MAX){r.errors.push('Record longer than '+MAX+' characters. Not analysed.');return r}
 // DKIM tag names are case-sensitive (RFC 6376 §3.2): P= is not p=.
 const {tags,order,problems}=tagList(rec,true);
 problems.forEach(p=>r.errors.push(p));
 r.tags=tags;
 for(const k of order)if(k!==k.toLowerCase()&&DKIM_TAGS.includes(k.toLowerCase()))r.errors.push('Tag '+k+'= is not '+k.toLowerCase()+'=. DKIM tag names are case-sensitive (RFC 6376 §3.2), so verifiers ignore it.');
 if(tags.has('v')&&(tags.get('v')!=='DKIM1'||order[0]!=='v'))r.errors.push('v=DKIM1 must be the first tag if present.');
 const k=tags.has('k')?tags.get('k'):'rsa';
 if(!tags.has('p'))r.errors.push('Missing p= (public key, lowercase p). Verifiers treat this selector as broken.');
 else if(tags.get('p')==='')r.notes.push('Empty p= means this selector is revoked. Mail signed with it fails DKIM.');
 else{
  const p=tags.get('p').replace(/\s+/g,'');
  const n=b64Bytes(p);
  if(n<0)r.errors.push('p= is not valid base64 (only A-Z, a-z, 0-9, + and /, in groups of four with correct = padding). Verifiers cannot decode it.');
  else if(k==='ed25519'&&n!==ED25519_KEY_BYTES)r.errors.push('k=ed25519 needs a '+ED25519_KEY_BYTES+'-byte public key (RFC 8463 §4). This p= decodes to '+n+' bytes, so verifiers cannot use it.');
  else if(k==='rsa'&&n<200)r.warnings.push('Public key is only about '+n+' bytes. That looks like 1024-bit RSA or shorter. Use 2048-bit.');
 }
 if(!['rsa','ed25519'].includes(k))r.warnings.push('k='+k+' is not rsa or ed25519. Most verifiers will not use it.');
 if(testingOn(tags.get('t')))r.notes.push('t=y: testing mode. Verifiers may treat failures as if the mail were unsigned.');
 for(const f of tFlags(tags.get('t')))if(!DKIM_T_FLAGS.includes(f))r.notes.push('Unknown t= flag "'+short(f)+'" is ignored by verifiers. RFC 6376 §3.6.1 defines only y (testing) and s (strict i= domain).');
 for(const t of order)if(!DKIM_TAGS.includes(t)&&!DKIM_TAGS.includes(t.toLowerCase()))r.notes.push('Unknown tag '+t+' is ignored by verifiers.');
 r.usable=r.errors.length===0;
 return r;
}
const DKIM_T_FLAGS=['y','s'];
// t= values are case-sensitive (RFC 6376 §3.2), so only lowercase y counts.
function tFlags(v){return v===undefined?[]:v.split(':').map(f=>f.trim()).filter(Boolean)}
function testingOn(v){return tFlags(v).includes('y')}
function keyLabel(p){return p===undefined?'missing':p===''?'empty (revoked)':p.replace(/\s+/g,'').length+'-character key ending …'+p.replace(/\s+/g,'').slice(-6)}
const KEY_CAVEAT=' This page checks only the text format. It does not check that the key matches your signing private key. Send a signed test message and confirm dkim=pass before relying on it.';
function diffDKIM(a,b){
 const out=[];
 if(b.del){out.push(['chg','DKIM selector record deleted. Mail still signed with this selector will fail DKIM.']);return out}
 if(!b.usable){out.push(['err','No effective comparison: the proposed DKIM record has the errors above, so verifiers would treat this selector as broken and its signatures fail. Fix them first.']);return out}
 const pb=b.tags.get('p');
 if(!a.present||!a.usable){
  out.push(['chg',(a.present?'The current DKIM record is unusable (errors above), so signatures with this selector fail today. ':'New DKIM selector record. The current box is empty, so this assumes nothing is published at this selector now. ')+(pb===''?'The proposed record is revoked (empty p=).':'The proposed record publishes public key text ('+keyLabel(pb)+').'+KEY_CAVEAT)]);
  return out;
 }
 const pa=a.tags.get('p');
 if((pa||'').replace(/\s+/g,'')!==(pb||'').replace(/\s+/g,'')){
  if(pb==='')out.push(['chg','Selector revoked (p= emptied). Mail signed with this selector will fail DKIM.']);
  else if(pa==='')out.push(['chg','Public key text added to a revoked selector ('+keyLabel(pb)+').'+KEY_CAVEAT]);
  else out.push(['chg','Public key replaced (key rotation): '+keyLabel(pa)+' → '+keyLabel(pb)+'. Mail signed with the old private key fails DKIM at this selector once the change propagates.'+KEY_CAVEAT]);
 }
 for(const k of new Set([...a.tags.keys(),...b.tags.keys()])){
  if(k==='p')continue;
  const x=a.tags.get(k),y=b.tags.get(k);
  if(x===y)continue;
  let msg='Tag '+k+': '+(x===undefined?'(absent)':x)+' → '+(y===undefined?'(absent)':y)+'.';
  if(k==='t'){
   // Whole colon-separated flags, compared both ways. Only the exact flag y enables testing (RFC 6376 §3.6.1).
   const fx=tFlags(x),fy=tFlags(y),label=f=>DKIM_T_FLAGS.includes(f)?f:f+' (unknown, ignored by verifiers)';
   const add=fy.filter(f=>!fx.includes(f)),rem=fx.filter(f=>!fy.includes(f));
   if(!add.length&&!rem.length){out.push(['info','Tag t: '+(x===undefined?'(absent)':x)+' → '+(y===undefined?'(absent)':y)+'. Same flags, so no change in meaning.']);continue}
   if(add.length)msg+=' Flags added: '+add.map(label).join(', ')+'.';
   if(rem.length)msg+=' Flags removed: '+rem.map(label).join(', ')+'.';
   const tx=testingOn(x),ty=testingOn(y);
   if(ty&&!tx)msg+=' Testing mode switched on.';
   else if(tx&&!ty)msg+=' Testing mode switched off. Failures now count.';
   else msg+=' Testing mode unchanged ('+(ty?'on':'off')+'). Only the y flag enables testing (RFC 6376 §3.6.1).';
   if(add.includes('s'))msg+=' With s, signatures whose i= domain is a subdomain of d= fail at this selector.';
   if(rem.includes('s'))msg+=' Without s, the i= domain may be a subdomain of d= again.';
  }
  if(k==='k')msg+=' The private key used for signing must be the same algorithm.';
  out.push(['chg',msg]);
 }
 return out;
}

// ---------- DMARC ----------
const PARENT='A policy published higher in the DNS tree (the organisational or parent domain) may still apply through the RFC 9989 tree walk.';
function parseDMARC(text){
 const s=splitRecords(text);
 const r={present:s.present,del:s.del,usable:false,errors:[],warnings:[],notes:[],tags:new Map(),eff:{}};
 if(!r.present)return r;
 s.problems.forEach(p=>r.errors.push(p));
 if(s.problems.length)return r;
 const dm=s.recs.filter(x=>/^v\s*=\s*DMARC1\s*(;|$)/.test(x));
 s.recs.filter(x=>!dm.includes(x)).forEach(x=>{
  if(/v\s*=\s*DMARC1/i.test(x))r.errors.push('"'+short(x)+'": v=DMARC1 must be the first tag, spelled exactly. Receivers ignore this record.');
  else r.notes.push('Ignored a non-DMARC line: "'+short(x)+'".');
 });
 if(!dm.length){r.errors.push('No valid DMARC record (must start with v=DMARC1).');return r}
 if(dm.length>1){r.errors.push(dm.length+' DMARC records. Receivers discard all DMARC records at this name. Keep one.');return r}
 const rec=dm[0];
 if(rec.length>MAX){r.errors.push('Record longer than '+MAX+' characters. Not analysed.');return r}
 const {tags,order,problems}=tagList(rec,false);
 problems.forEach(p=>r.errors.push(p));
 r.tags=tags;
 const check=(k,re,what)=>{if(tags.has(k)&&!re.test(tags.get(k)))r.errors.push(k+'='+tags.get(k)+' is not valid. Expected '+what+'.')};
 check('p',/^(none|quarantine|reject)$/,'none, quarantine or reject');
 check('sp',/^(none|quarantine|reject)$/,'none, quarantine or reject');
 check('np',/^(none|quarantine|reject)$/,'none, quarantine or reject');
 check('psd',/^[ynu]$/,'y, n or u');
 check('t',/^[yn]$/,'y or n');
 check('adkim',/^[rs]$/,'r or s');
 check('aspf',/^[rs]$/,'r or s');
 check('fo',/^[01ds](\s*:\s*[01ds])*$/,'0, 1, d or s separated by colons');
 for(const k of ['rua','ruf'])if(tags.has(k))for(const u of uris(tags.get(k))){
  if(!/^mailto:[^@\s]+@[^@\s]+$/i.test(u))r.warnings.push(k+' address "'+short(u)+'" is not a mailto: address. Most receivers only send to mailto: URIs.');
 }
 if(!tags.has('p'))r.warnings.push('No p= tag. Receivers generally treat this as p=none (monitoring only).');
 for(const k of order){
  if(DMARC_LEGACY.includes(k)){
   if(k==='pct')r.warnings.push('pct='+tags.get('pct')+' was removed in RFC 9989, which replaces RFC 7489. Receivers that follow RFC 9989 ignore it. Use t=y for a test rollout (about like pct=0) or t=n / no t for full enforcement (about like pct=100). Values in between have no equivalent.');
   else r.warnings.push(k+'= was removed in RFC 9989 and is ignored by receivers that follow it. Safe to delete.');
  }else if(!DMARC_TAGS.includes(k))r.warnings.push('Unknown tag '+k+'. Receivers must ignore unknown tags (RFC 9989 §4.7). Check for a typo.');
 }
 if(tags.get('p')==='none'&&!tags.has('rua'))r.notes.push('p=none with no rua= collects nothing: monitoring mode with no reports.');
 const pol=v=>/^(none|quarantine|reject)$/.test(v||'')?v:null;
 const p=pol(tags.get('p'))||'none';
 const sp=pol(tags.get('sp'))||p;
 r.eff={p,sp,np:pol(tags.get('np'))||sp,t:tags.get('t')==='y'?'y':'n',adkim:tags.get('adkim')==='s'?'s':'r',aspf:tags.get('aspf')==='s'?'s':'r',psd:/^[ynu]$/.test(tags.get('psd')||'')?tags.get('psd'):'u'};
 r.usable=r.errors.length===0;
 return r;
}
function uris(v){return (v||'').split(',').map(x=>x.trim()).filter(Boolean)}
function uriKey(u){const m=u.match(/^mailto:(.*)@([^@]*)$/i);return m?'mailto:'+m[1]+'@'+m[2].toLowerCase():u}
function applied(e,k){return e.t==='y'?ONE_LEVEL_DOWN[e[k]]:e[k]}
function diffDMARC(a,b){
 const out=[];
 if(b.del){out.push(['chg','DMARC record deleted at this name. '+PARENT+' If none exists, receivers apply no DMARC policy, and the rua/ruf addresses in this record stop getting reports. Check the parent _dmarc record before deleting.']);return out}
 if(!b.usable){out.push(['err','No effective comparison: receivers ignore the proposed DMARC value at this name because of the errors above. '+PARENT+' If none exists, no DMARC policy applies and no reports are sent. Fix the errors first.']);return out}
 const names={p:'Domain policy',sp:'Subdomain policy',np:'Non-existent subdomain policy'};
 if(!a.present||!a.usable){
  out.push(['chg',(a.present?'The current DMARC value is unusable (errors above), so receivers ignore it today and only a parent policy, if any, applies. ':'New DMARC record. The current box is empty, so this assumes no record is published at this name now. ')+'The proposed record publishes domain policy '+b.eff.p+' ('+POLICY_WORDS[b.eff.p]+').'+(b.eff.t==='y'?' With t=y, receivers following RFC 9989 apply '+applied(b.eff,'p')+' instead.':'')]);
  return out;
 }
 const anyT=a.eff.t==='y'||b.eff.t==='y';
 for(const k of ['p','sp','np']){
  const x=a.eff[k],y=b.eff[k];
  if(x===y)continue;
  const implicit=!b.tags.has(k)&&k!=='p'?' (inherited, not set explicitly)':'';
  if(anyT)out.push(['chg',names[k]+' published: '+x+' → '+y+implicit+'. Test mode changes what receivers apply, see below.']);
  else out.push(['chg',names[k]+': '+x+' → '+y+implicit+'. '+(STRENGTH[y]>STRENGTH[x]?'Stricter':'Weaker')+': receivers are asked to give failing mail '+POLICY_WORDS[y]+'.']);
 }
 if(a.eff.t!==b.eff.t)out.push(['chg',b.eff.t==='y'?'Test mode on (t=y): receivers following RFC 9989 apply one level less than the published policy (reject is applied as quarantine, quarantine as none). Receivers that only follow RFC 7489 ignore t and apply the published policy.':'Test mode off (t=n or no t): receivers are asked to apply the published policy in full.']);
 if(anyT){
  const parts=[['p','domain'],['sp','subdomains'],['np','non-existent subdomains']].map(([k,label])=>{
   const x=applied(a.eff,k),y=applied(b.eff,k);
   return label+' '+x+' → '+y+' ('+(x===y?'unchanged':STRENGTH[y]>STRENGTH[x]?'stricter':'weaker')+')';
  });
  out.push(['chg','Expected handling by RFC 9989 receivers: '+parts.join(', ')+'.']);
 }
 const pa=a.tags.get('pct'),pb=b.tags.get('pct');
 if(pa!==pb){
  if(pb===undefined)out.push(['chg','pct='+pa+' removed. Good for RFC 9989, which no longer has pct.'+(pa!=='100'&&b.eff.t!=='y'?' Note: the policy now applies to all failing mail, not '+pa+'%.':'')]);
  else out.push(['chg','pct: '+(pa===undefined?'(absent)':pa)+' → '+pb+'. pct was removed in RFC 9989, so receivers that follow it ignore this. Prefer t=y or t=n.']);
 }
 for(const k of ['rua','ruf']){
  // Local parts keep their case (RFC 5321 §2.3.11). Only the scheme and domain are case-insensitive.
  const ua=uris(a.tags.get(k)),ub=uris(b.tags.get(k)),ka=ua.map(uriKey),kb=ub.map(uriKey);
  const label=k==='rua'?'aggregate report':'failure report';
  let added=ub.filter((u,i)=>!ka.includes(kb[i])),removed=ua.filter((u,i)=>!kb.includes(ka[i]));
  for(const u of [...added]){
   const old=removed.find(o=>uriKey(o).toLowerCase()===uriKey(u).toLowerCase());
   if(!old)continue;
   added=added.filter(x=>x!==u);removed=removed.filter(x=>x!==old);
   out.push(['chg','Spelling of '+label+' address changed: '+old+' → '+u+'. Only the letter case of the mailbox name (the part before @) differs. Many mail systems ignore that case, but RFC 5321 §2.3.11 lets the receiving system treat it as significant, so this page cannot tell whether reports still reach the same mailbox. Confirm with whoever runs that mailbox, or keep the original spelling.']);
  }
  added.forEach(u=>out.push(['chg','Added '+label+' address '+u+'.'+(k==='ruf'?' Failure reports can contain message details. Many receivers never send them.':'')+' If it is on another domain, that domain must publish an authorisation record.']));
  removed.forEach(u=>out.push(['chg','Removed '+label+' address '+u+'. Reports will stop going there.']));
 }
 for(const k of ['adkim','aspf']){
  if(a.eff[k]!==b.eff[k])out.push(['chg',(k==='adkim'?'DKIM':'SPF')+' alignment: '+(a.eff[k]==='s'?'strict':'relaxed')+' → '+(b.eff[k]==='s'?'strict':'relaxed')+'. '+(b.eff[k]==='s'?'Stricter: the domain must match the From domain exactly, so subdomain senders may stop aligning.':'Looser: subdomains of the same organisational domain also align.')]);
 }
 if(a.eff.psd!==b.eff.psd)out.push(['chg','psd: '+a.eff.psd+' → '+b.eff.psd+'. psd=y marks a public suffix domain operator, psd=n marks an organisational domain, u (default) means unspecified. Most domains should leave it out.']);
 for(const k of ['fo','rf','ri']){
  const x=a.tags.get(k),y=b.tags.get(k);
  if(x!==y)out.push(['chg','Tag '+k+': '+(x===undefined?'(absent)':x)+' → '+(y===undefined?'(absent)':y)+'.'+(k!=='fo'?' (removed in RFC 9989)':' Controls when failure reports are generated.')]);
 }
 for(const k of b.tags.keys())if(!DMARC_TAGS.includes(k)&&!DMARC_LEGACY.includes(k)&&a.tags.get(k)!==b.tags.get(k))out.push(['chg','Unknown tag '+k+' changed. Receivers ignore it.']);
 return out;
}

// ---------- helpers ----------
function short(s){return s.length>60?s.slice(0,57)+'…':s}
function hasPrivate(t){return /PRIVATE KEY/i.test(t||'')}

function review(values){
 // values: {spf:[cur,new], dkim:[cur,new], dmarc:[cur,new]}
 const sections=[];
 const spec=[['spf','SPF',parseSPF,diffSPF],['dkim','DKIM',parseDKIM,diffDKIM],['dmarc','DMARC',parseDMARC,diffDMARC]];
 for(const [id,title,parse,diff] of spec){
  const [c,n]=values[id];
  if(!c.trim()&&!n.trim())continue;
  if(hasPrivate(c)||hasPrivate(n)){sections.push({id,title,items:[['err','A private key was pasted. Remove it now and treat that key as exposed. Nothing was analysed.']]});continue}
  const a=parse(c),b=parse(n);
  const items=[];
  if(a.del){items.push(['err','DELETE only works in the Proposed box. Paste the record that is published now in the Current box.']);sections.push({id,title,items});continue}
  for(const [r,who] of [[b,'Proposed'],[a,'Current']]){
   r.errors.forEach(e=>items.push(['err',who+' error: '+e]));
   r.warnings.forEach(e=>items.push(['warn',who+' warning: '+e]));
  }
  if(!b.present&&!b.del){
   // empty proposed box: deletion or an incomplete paste. Never guess.
   items.push(['warn','The Proposed box is empty. This page cannot tell a deletion from an incomplete paste, so it predicts nothing. Paste the complete proposed record, or type DELETE in the Proposed box if you mean to remove the record.']);
   sections.push({id,title,items});continue;
  }
  if(b.del&&!a.present){items.push(['info','Nothing to compare: the Current box is empty. Paste the record you plan to delete.']);sections.push({id,title,items});continue}
  const d=diff(a,b);
  const changes=d.filter(x=>x[0]==='chg'||x[0]==='err');
  if(!changes.length)items.push(['info','No changes in meaning.']);
  d.forEach(x=>items.push([x[0],(x[0]==='info'?'Note: ':x[0]==='err'?'Result: ':'Change: ')+x[1]]));
  b.notes.forEach(e=>items.push(['info','Proposed note: '+e]));
  sections.push({id,title,items});
 }
 return sections;
}

// ---------- page ----------
if(typeof document!=='undefined'){
 const ids=['spf-cur','spf-new','dkim-cur','dkim-new','dmarc-cur','dmarc-new'];
 const el=id=>document.getElementById(id);
 const sample={
  'spf-cur':'v=spf1 include:_spf.mail-a.example ip4:192.0.2.0/24 ~all',
  'spf-new':'v=spf1 include:_spf.mail-a.example include:send.mail-b.example -all',
  'dkim-cur':'v=DKIM1; k=rsa; p=QUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFBQUFB',
  'dkim-new':'v=DKIM1; k=rsa; p=QkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJCQkJC',
  'dmarc-cur':'v=DMARC1; p=none; pct=100; rua=mailto:dmarc@reports.example.invalid',
  'dmarc-new':'v=DMARC1; p=quarantine; t=y; rua=mailto:dmarc@reports.example.invalid,mailto:audit@example.invalid'
 };
 const render=()=>{
  const v={};
  for(const k of ['spf','dkim','dmarc'])v[k]=[el(k+'-cur').value,el(k+'-new').value];
  const secs=review(v);
  const out=el('out');out.replaceChildren();
  let nErr=0,nWarn=0,nChg=0;
  const lines=['MailAuthLab Change Review (offline). Generated from pasted text only; not checked against live DNS. Not a backup.',''];
  for(const s of secs){
   const sec=document.createElement('section'),h=document.createElement('h2'),ul=document.createElement('ul');
   sec.id='res-'+s.id;h.textContent=s.title;
   lines.push(s.title);
   for(const [cls,text] of s.items){
    if(cls==='err')nErr++;else if(cls==='warn')nWarn++;else if(cls==='chg')nChg++;
    const li=document.createElement('li');li.className=cls;li.textContent=text;ul.append(li);
    lines.push('- '+text);
   }
   lines.push('');
   sec.append(h,ul);out.append(sec);
  }
  if(secs.length){
   const p=document.createElement('p');p.id='summary';
   p.textContent=nChg+' change'+(nChg===1?'':'s')+', '+nErr+' error'+(nErr===1?'':'s')+', '+nWarn+' warning'+(nWarn===1?'':'s')+'.';
   out.prepend(p);
   const rb=document.createElement('p');rb.id='rollback';rb.textContent=ROLLBACK;out.append(rb);
   lines.splice(1,0,p.textContent);
   lines.push(ROLLBACK);
  }
  el('note').value=secs.length?lines.join('\n'):'';
 };
 ids.forEach(id=>{el(id).addEventListener('input',render)});
 el('sample').onclick=()=>{
  if(ids.some(id=>el(id).value)&&!confirm('Replace what you pasted with the synthetic example?'))return;
  ids.forEach(id=>{el(id).value=sample[id]});render();
 };
 el('clear').onclick=()=>{ids.forEach(id=>{el(id).value=''});render()};
}
