/* ===== ENGINE (pure) ===== */
const WR_OPTIONS=[[2,'Too conservative'],[3,'Conservative'],[4,'Optimal'],[5,'Aggressive'],[6,'Very aggressive']];
function estimate(e){
  const years=e.retAge-e.age;
  const monthlyAtRet=e.monthly*Math.pow(1+e.infl/100,years)*(1+e.life/100);
  const annual=monthlyAtRet*12;
  const gross=annual/(1-(e.tax||0)/100);   // withdrawal needed so that `annual` is left after tax
  return{years,monthlyAtRet,annual,gross,taxAnnual:gross-annual,corpus:gross/(e.wr/100)};
}
/* ----- Monte Carlo stress test -----
   p: {age, retAge, life, start, sip, step, ret, vol, infl, crash, crashYrs, monthly (today), lifeChg, tax, guard,
       inc:[{amt (₹/yr today), start, end, idx}], exp:[{cost (today ₹), age}]}
   Balance index t = start of age p.age+t (t = 0..N). Withdrawals at the start of each year, then the return. */
/* ----- Historical India data (data/india-history.js) -----
   Joint rows (equity total return, CPI) for every year both exist, 1980-2025. Equity = Sensex price return + dividend adjustment. */
const HIST=(()=>{
  const D=window.INDIA_HISTORY;if(!D)return null;
  const tri=(D.triAdjPct||0)/100,rows=[];
  Object.keys(D.sensexPri).map(Number).sort((a,b)=>a-b).forEach(y=>{if(D.cpi[y]!==undefined)rows.push({y,eq:D.sensexPri[y]/100+tri,cpi:D.cpi[y]/100});});
  const n=rows.length,eqMean=rows.reduce((s,r)=>s+r.eq,0)/n,cpiMean=rows.reduce((s,r)=>s+r.cpi,0)/n;
  const eqSd=Math.sqrt(rows.reduce((s,r)=>s+(r.eq-eqMean)**2,0)/(n-1));
  const tpl={};(D.templates||[]).forEach(t=>{tpl[t.id]={name:t.id,seq:t.annual_sequence_years.map(s=>({eq:s.largecap_pri_pct/100+tri,cpi:s.cpi_pct/100}))};});
  return{rows,n,eqMean,eqSd,cpiMean,tpl,y0:rows[0].y,y1:rows[n-1].y};
})();
function rngSeed(a){return()=>{a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
function mcRun(p,opt){
  const trials=opt.trials||1000,N=Math.max(0,p.life-p.age),i=p.infl/100,mu=p.ret/100,sd=p.vol/100,tax=Math.min(.9,(p.tax||0)/100);
  // hist = resample real Indian years (equity + CPI together); otherwise a normal draw and one fixed inflation rate
  const hist=p.model==='hist'&&!!HIST,wEq=hist?p.wEq:0,oMu=hist?p.oMu/100:0,oSd=hist?p.oSd/100:0,rp=hist&&p.replay?p.replay:null;
  const hc=hist?(p.hc||0):0,hMean=hist?wEq*(HIST.eqMean-hc)+(1-wEq)*oMu:0,hVol=hist?Math.hypot(wEq*HIST.eqSd,(1-wEq)*oSd):0;
  const hShift=hist?mu-hMean:0,hScale=hist&&hVol>0?sd/hVol:1;
  const yrs=[];
  for(let t=0;t<N;t++){
    const a=p.age+t,F=Math.pow(1+i,t),pre=a<p.retAge;
    let one=0,one0=0;for(const x of p.exp)if(x.age===a){one+=x.cost*F;one0+=x.cost;}
    let inc=0,incIdx=0,incFlat=0;for(const x of p.inc)if(a>=x.start&&a<=x.end){inc+=x.amt*(x.idx?F:1);if(x.idx)incIdx+=x.amt;else incFlat+=x.amt;}
    const living0=pre?0:p.monthly*12*(1+p.lifeChg/100);
    yrs.push({a,F,one,inc,pre,one0,incIdx,incFlat,living0,contrib:pre?p.sip*12*Math.pow(1+p.step/100,t):0,
      living:pre?0:living0*F,rk:(!pre&&rp)?a-p.retAge:-1,
      crash:(!pre&&p.crash<0&&a<p.retAge+p.crashYrs)?p.crash/100:null});
  }
  // one path; draw(y) gives the year's return, rec (optional) collects the cash flows.
  // stoch: this path carries its own price level (historical mode); otherwise the fixed-inflation table above is used.
  function path(draw,useCrash,rec,store,k,stoch){
    let bal=p.start,dep=null,cuts=0,mult=1,prevR=0,Fp=1;
    if(rec){rec.bal=[bal];rec.rows=[];}
    if(store)store[0][k]=bal;
    for(let t=0;t<N;t++){
      const y=yrs[t];let r=draw(y);if(useCrash&&y.crash!==null)r=y.crash;
      const F=stoch?Fp:y.F,one=stoch?y.one0*F:y.one,inc=stoch?y.incFlat+y.incIdx*F:y.inc,lv=stoch?y.living0*F:y.living;
      let living=0,gross=0,taxA=0,cut=false;
      if(y.pre)bal+=y.contrib+inc-one;
      else{
        if(p.guard&&t>0&&prevR<0&&!yrs[t-1].pre)mult/=(1+i);   // skip this year's inflation raise
        const g=m=>{const need=lv*m+one-inc;return need>0?need/(1-tax):need;};
        gross=g(mult);
        if(p.guard&&bal>0&&gross>0&&gross/bal>.065){mult*=.9;cuts++;cut=true;gross=g(mult);}
        living=lv*mult;
        const need=living+one-inc;taxA=need>0?gross-need:0;
        bal-=gross;
      }
      if(bal<0){if(dep===null)dep=y.a;bal=0;}
      if(bal>0)bal*=1+r;
      prevR=r;
      if(stoch)Fp*=1+hCpi;
      if(store)store[t+1][k]=bal;
      if(rec){rec.bal.push(bal);rec.rows.push({age:y.a,F,pre:y.pre,contrib:y.contrib,living,one,inc,tax:taxA,gross,cut});}
    }
    return{bal,dep,cuts};
  }
  const rnd=rngSeed(opt.seed||42);
  const normal=()=>{let u=0;while(u===0)u=rnd();return Math.sqrt(-2*Math.log(u))*Math.cos(2*Math.PI*rnd());};
  let hCpi=0;   // this year's inflation, set by histDraw()
  const draw=()=>Math.max(-.95,mu+sd*normal());
  const histDraw=y=>{
    if(y.rk>=0&&y.rk<rp.length){const s=rp[y.rk];hCpi=s.cpi;return Math.max(-.95,wEq*s.eq+(1-wEq)*oMu);}   // replay the real year as it happened
    const row=HIST.rows[Math.floor(rnd()*HIST.n)];
    const oth=wEq<1?Math.max(-.95,oMu+oSd*normal()):0;
    hCpi=Math.max(0,i+row.cpi-HIST.cpiMean);   // your inflation level, with the real year-to-year swings
    return Math.max(-.95,hMean+(wEq*(row.eq-hc)+(1-wEq)*oth-hMean)*hScale+hShift);
  };
  const store=opt.full?Array.from({length:N+1},()=>new Float64Array(trials)):null;
  const ends=new Float64Array(trials),deps=[];let ok=0,cutsT=0;
  for(let k=0;k<trials;k++){
    const o=path(hist?histDraw:draw,true,null,store,k,hist);
    ends[k]=o.bal;cutsT+=o.cuts;
    if(o.dep===null)ok++;else deps.push(o.dep);
  }
  ends.sort();deps.sort((a,b)=>a-b);
  const q=(arr,f)=>arr.length?arr[Math.floor(f*(arr.length-1))]:0;
  const R={N,success:ok/trials,e10:q(ends,.1),e50:q(ends,.5),e90:q(ends,.9),depMed:deps.length?q(deps,.5):null,avgCuts:cutsT/trials};
  if(opt.full){
    R.p10=[];R.p50=[];R.p90=[];
    for(let t=0;t<=N;t++){const s=store[t].slice().sort();R.p10.push(q(s,.1));R.p50.push(q(s,.5));R.p90.push(q(s,.9));}
    R.samples=[];for(let k=0;k<Math.min(80,trials);k++)R.samples.push(store.map(col=>col[k]));
    R.det={};const d=path(()=>mu,false,R.det,null,0,false);R.det.dep=d.dep;R.det.cuts=d.cuts;   // steady returns, no crash
  }
  return R;
}
/* Coast FIRE: corpus is a future (nominal) amount, so discount with the nominal return. */
function coast(corpus,years,retPct,savings){
  const g=Math.pow(1+retPct/100,years);
  const number=corpus/g;
  const gapToday=Math.max(0,number-savings);
  const gapFuture=Math.max(0,corpus-savings*g);
  const i=Math.pow(1+retPct/100,1/12)-1,n=12*years;
  let sip=0;
  if(gapFuture>0&&n>0)sip=i>0?gapFuture*i/(Math.pow(1+i,n)-1):gapFuture/n;
  return{number,growth:g,reached:savings>=number,surplus:Math.max(0,savings-number),gapToday,gapFuture,sip};
}
/* ===== END ENGINE ===== */

const $=id=>document.getElementById(id);
const inr=n=>'₹'+Math.round(n).toLocaleString('en-IN');
const cr=n=>(n/1e7).toLocaleString('en-IN',{minimumFractionDigits:2,maximumFractionDigits:2});
const crv=n=>cr(n)+' Cr';
const DEFAULT_EST={age:35,retAge:60,monthly:50000,infl:6,life:0,wr:4,tax:0};
let est={...DEFAULT_EST};

function readEst(){
  const g=id=>parseFloat($(id).value);
  est={age:g('age'),retAge:g('retAge'),monthly:g('monthly'),infl:g('infl'),life:isNaN(g('life'))?0:g('life'),tax:isNaN(g('tax'))?0:g('tax'),wr:est.wr};
}
function writeEst(){
  $('age').value=est.age;$('retAge').value=est.retAge;$('monthly').value=est.monthly;$('infl').value=est.infl;$('life').value=est.life;$('tax').value=est.tax;
}
function validEst(){
  const e=est;
  if([e.age,e.retAge,e.monthly,e.infl].some(isNaN))return'Please fill in all required fields.';
  if(e.retAge<e.age)return'Retirement age cannot be below current age.';
  if(e.monthly<=0)return'Monthly expenses must be greater than zero.';
  if(e.age<0||e.retAge>100)return'Ages must be between 0 and 100.';
  if(e.infl<0||e.infl>50)return'Inflation must be between 0% and 50%.';
  if(e.life<=-100)return'Lifestyle change must be above −100%.';
  if(e.tax<0||e.tax>50)return'Tax on withdrawals must be between 0% and 50%.';
  return'';
}
var coastManual=false,taxManual=false,acReady=false;
function fiSave(){
  try{localStorage.setItem('fi',JSON.stringify({est,coastRet:parseFloat($('coastRet').value),coastManual,taxManual,tiers:TIERS.map(t=>parseFloat($('tp'+t.id).value))}));}catch(_){}
}
function renderChips(){
  $('wrChips').innerHTML=WR_OPTIONS.map(([v,l])=>`<button type="button" class="chip ${est.wr===v?'on':''}" data-wr="${v}"><b>${v}%</b><small>${l}</small></button>`).join('');
  $('wrChips').querySelectorAll('.chip').forEach(b=>b.onclick=()=>{est.wr=+b.dataset.wr;renderChips();renderEst();});
}
const countState={};
function countUp(valId,crId,target,key){
  const v=$(valId),c=$(crId);if(!v)return;
  const st=countState[key]||(countState[key]={shown:null,anim:null});
  if(st.anim){try{st.anim.stop()}catch(e){}st.anim=null;}
  const from=st.shown;st.shown=target;
  const reduce=matchMedia('(prefers-reduced-motion:reduce)').matches;
  if(from===null||from===target||reduce||!(window.Motion&&Motion.animate))return;
  st.anim=Motion.animate(from,target,{duration:.7,ease:'easeOut',onUpdate:n=>{v.textContent=inr(n);c.textContent=crv(n);},onComplete:()=>{v.textContent=inr(target);c.textContent=crv(target);}});
}
function renderCoast(r){
  const ret=parseFloat($('coastRet').value),sv=$('coastSave').value===''?0:parseFloat($('coastSave').value);
  let err='';
  if(isNaN(ret)||ret<0||ret>30)err='Enter an expected return between 0% and 30%.';
  else if(isNaN(sv)||sv<0)err='Current savings cannot be negative.';
  $('coastErr').textContent=err;
  if(err||!r){$('coastRes').innerHTML='';$('coastTable').innerHTML='';return;}
  const c=coast(r.corpus,r.years,ret,sv);
  let status;
  if(c.reached)status=`<div class="res"><div class="k">Status</div><div class="v" style="color:var(--good)">Coast FIRE reached ✓</div><div class="s">${inr(c.surplus)} above the Coast number</div></div>`;
  else status=`<div class="res"><div class="k">Still to build today</div><div class="v">${inr(c.gapToday)}</div><div class="s">${crv(c.gapToday)} short of the Coast number</div></div>`;
  const sip=c.reached?`<div class="res"><div class="k">Monthly investment needed</div><div class="v">None</div><div class="s">Let it compound</div></div>`
    :r.years===0?`<div class="res"><div class="k">Monthly investment needed</div><div class="v">–</div><div class="s">Retiring now: invest the gap lump sum</div></div>`
    :`<div class="res"><div class="k">Or invest monthly instead</div><div class="v">${inr(c.sip)}</div><div class="s">for ${r.years} yrs at ${ret}% (end of month)</div></div>`;
  $('coastRes').innerHTML=`
   <div class="res big"><div class="k">Coast FIRE number — invest this today, then stop</div><div class="v" id="coastVal">${inr(c.number)}</div><div class="s"><span id="coastCr">${crv(c.number)}</span> · grows ${c.growth.toFixed(2)}× to ${crv(r.corpus)} by age ${est.retAge}</div></div>
   ${status}${sip}
   <div class="res"><div class="k">Your savings today</div><div class="v">${inr(sv)}</div><div class="s">${c.number>0?(sv/c.number*100).toFixed(0):0}% of Coast number</div></div>`;
  countUp('coastVal','coastCr',c.number,'coast');
  const rows=[[Math.max(0,ret-2),'Lower return'],[ret,'Your assumption'],[ret+2,'Higher return']];
  let h='<thead><tr><th>Scenario</th><th>Return</th><th>Coast number today</th><th>Growth</th></tr></thead><tbody>';
  rows.forEach(([x,l])=>{const k=coast(r.corpus,r.years,x,sv);h+=`<tr><td>${l}</td><td>${(+x.toFixed(2))}%</td><td>${inr(k.number)} (${cr(k.number)} Cr)</td><td>${k.growth.toFixed(2)}×</td></tr>`;});
  h+=`<tr><td>With 15% safety buffer</td><td>${ret}%</td><td>${inr(c.number*1.15)} (${cr(c.number*1.15)} Cr)</td><td>${c.growth.toFixed(2)}×</td></tr></tbody>`;
  $('coastTable').innerHTML=h;
}
/* FIRE tiers: spending level as a % of the planned expenses entered in Stage 1 */
const TIERS=[
  {id:'Lean',name:'Lean FIRE',pct:70,color:'--good',desc:'Frugal retirement: essentials only, little room for extras.'},
  {id:'Chubby',name:'Chubby FIRE',pct:150,color:'--accent',desc:'Comfortable: room for travel, hobbies and a safety cushion.'},
  {id:'Fat',name:'Fat FIRE',pct:200,color:'--warn',desc:'Affluent: generous lifestyle with few trade-offs.'},
];
function buildTiers(){
  $('tiers').innerHTML=TIERS.map(t=>`<div class="tier" style="--tc:var(${t.color})">
    <div class="tier-h"><b>${t.name}</b><span class="tier-in"><input id="tp${t.id}" type="number" min="10" max="1000" step="5" value="${t.pct}" aria-label="${t.name} spending as % of your expenses"><span>% of your expenses</span></span></div>
    <p class="tier-d">${t.desc}</p>
    <div class="tier-k">Corpus needed at retirement</div>
    <div class="tier-v" id="tv${t.id}">–</div><div class="tier-s"><span id="tc${t.id}">–</span> · <span id="tx${t.id}">–</span></div>
    <dl><dt>Monthly expenses today</dt><dd id="tt${t.id}">–</dd>
    <dt>Monthly at retirement</dt><dd id="tm${t.id}">–</dd>
    <dt>First-year annual</dt><dd id="ta${t.id}">–</dd>
    <dt>Coast FIRE number today</dt><dd id="tk${t.id}">–</dd></dl></div>`).join('');
  TIERS.forEach(t=>$('tp'+t.id).addEventListener('input',renderEst));
}
function renderTiers(r){
  const ret=parseFloat($('coastRet').value),sv=$('coastSave').value===''?0:parseFloat($('coastSave').value);
  TIERS.forEach(t=>{
    const pct=parseFloat($('tp'+t.id).value),ok=r&&!isNaN(pct)&&pct>0;
    const ids=['tv','tc','tx','tt','tm','ta','tk'].map(k=>$(k+t.id));
    if(!ok){ids.forEach(e=>e.textContent='–');return;}
    const f=pct/100,corpus=r.corpus*f,mAt=r.monthlyAtRet*f;
    $('tv'+t.id).textContent=inr(corpus);$('tc'+t.id).textContent=crv(corpus);
    const d=(f-1)*100;$('tx'+t.id).textContent=d===0?'same as your plan':`${d>0?'+':'−'}${Math.abs(d).toFixed(0)}% vs your plan`;
    $('tt'+t.id).textContent=inr(est.monthly*f);$('tm'+t.id).textContent=inr(mAt);$('ta'+t.id).textContent=inr(mAt*12);
    $('tk'+t.id).textContent=(isNaN(ret)||ret<0||ret>30||isNaN(sv))?'–':inr(coast(corpus,r.years,ret,0).number);
    countUp('tv'+t.id,'tc'+t.id,corpus,'tier'+t.id);
  });
}
function renderEst(){
  readEst();
  const err=validEst();$('estErr').textContent=err;
  $('resEmpty').hidden=!err;$('coastEmpty').hidden=!err;$('tiersEmpty').hidden=!err;
  scheduleStress();if(!err)fiSave();
  if(err){$('estRes').innerHTML='';renderCoast(null);renderTiers(null);return;}
  const r=estimate(est);
  $('estRes').innerHTML=`
   <div class="res big"><div class="k">Corpus needed at retirement</div><div class="v" id="bigVal">${inr(r.corpus)}</div><div class="s"><span id="bigCr">${crv(r.corpus)}</span> · ${+(100/est.wr).toFixed(1)}× first-year expenses${r.taxAnnual>0?` · incl. ${inr(r.taxAnnual)}/yr for tax`:''}</div></div>
   <div class="res"><div class="k">Yrs until retirement</div><div class="v">${r.years}</div></div>
   <div class="res"><div class="k">Monthly expenses at retirement</div><div class="v">${inr(r.monthlyAtRet)}</div></div>
   <div class="res"><div class="k">First-year annual expenses</div><div class="v">${inr(r.annual)}</div></div>`;
  countUp('bigVal','bigCr',r.corpus,'corpus');
  renderCoast(r);renderTiers(r);
}

const ICONS={dark:'<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v2M12 20v2M4.9 4.9l1.4 1.4M17.7 17.7l1.4 1.4M2 12h2M20 12h2M4.9 19.1l1.4-1.4M17.7 6.3l1.4-1.4"/></svg>',
 light:'<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M21 12.8A9 9 0 1 1 11.2 3a7 7 0 0 0 9.8 9.8z"/></svg>'};
function applyTheme(t){document.documentElement.dataset.theme=t;$('themeBtn').innerHTML=ICONS[t];$('themeBtn').setAttribute('aria-pressed',t==='dark');scheduleStress();}
let saved=null;try{saved=localStorage.getItem('theme');}catch(e){}
if(saved!=='light'&&saved!=='dark')saved='dark';
applyTheme(saved);
$('themeBtn').onclick=()=>{const t=document.documentElement.dataset.theme==='dark'?'light':'dark';try{localStorage.setItem('theme',t);}catch(_){}applyTheme(t);};
/* FI Number inputs persist too (key 'fi') */
try{const j=JSON.parse(localStorage.getItem('fi')||'null');if(j&&j.est){const e={...DEFAULT_EST};Object.keys(e).forEach(k=>{if(typeof j.est[k]==='number'&&isFinite(j.est[k]))e[k]=j.est[k];});est=e;
  if(j.taxManual===true)taxManual=true;
  if(j.coastManual===true&&typeof j.coastRet==='number'){coastManual=true;$('coastRet').value=j.coastRet;}}}catch(_){}
buildTiers();writeEst();renderChips();
try{const j=JSON.parse(localStorage.getItem('fi')||'null');if(j&&Array.isArray(j.tiers))TIERS.forEach((t,i)=>{if(typeof j.tiers[i]==='number'&&isFinite(j.tiers[i]))$('tp'+t.id).value=j.tiers[i];});}catch(_){}
renderEst();
$('tax').addEventListener('input',()=>{taxManual=$('tax').value.trim()!=='';syncTax();});
$('coastRet').addEventListener('input',()=>{coastManual=$('coastRet').value.trim()!=='';syncCoastRet();});
['coastRet','coastSave','age','retAge','monthly','infl','life','tax'].forEach(id=>$(id).addEventListener('input',renderEst));

/* ----- tabs ----- */
/* Shared state (est) is global, so any tab can read/write it: set est fields, then call renderEst(). */
const TABS=['journey','fi','stress'];
function showTab(t){
  if(!TABS.includes(t))t='fi';
  TABS.forEach(k=>{
    const on=k===t;$('tab-'+k).hidden=!on;
    const b=$('t-'+k);b.setAttribute('aria-selected',on);b.tabIndex=on?0:-1;
  });
  try{localStorage.setItem('tab',t);}catch(_){}
  if(t==='stress'){stAnimKey='';scheduleStress();}
}
TABS.forEach(k=>$('t-'+k).onclick=()=>{showTab(k);history.replaceState(null,'','#'+k);});
let tab0=location.hash.slice(1);
if(!TABS.includes(tab0)){try{tab0=localStorage.getItem('tab');}catch(_){}}
showTab(tab0);

/* ----- net worth (Current Journey tab) ----- */
const NW_DEFAULT={
  assets:[['Business investment',0],['FD',0],['PF',0],['Gold',0],['Equity US',1],['Equity India',1],['Equity MS',1],['Equity SF',1],['Agri land',2],['Real estate',2]]
    .map(([name,g])=>({name,val:'',g})),
  liabs:['House loan','Car loan','Personal loan'].map(name=>({name,val:''}))
};
let nw=null;
try{const j=JSON.parse(localStorage.getItem('nw')||'null');if(j&&Array.isArray(j.assets)&&Array.isArray(j.liabs))nw=j;}catch(_){}
if(!nw)nw=JSON.parse(JSON.stringify(NW_DEFAULT));
function nwSave(){try{localStorage.setItem('nw',JSON.stringify(nw));}catch(_){}}
const nwSum=l=>l.reduce((t,x)=>t+(parseFloat(x.val)||0),0);
function nwTotals(){const a=nwSum(nw.assets),l=nwSum(nw.liabs);return{assets:a,liabilities:l,net:a-l};}
const esc=t=>String(t).replace(/&/g,'&amp;').replace(/"/g,'&quot;').replace(/</g,'&lt;');
function nwRow(k,x,i){
  return `<tr class="${k=='assets'?'ga':'gl'}" data-k="${k}" data-i="${i}"><td><input type="text" data-f="name" value="${esc(x.name)}" aria-label="Item name"></td>
   <td><input type="text" inputmode="decimal" autocomplete="off" data-f="val" value="${x.val}" placeholder="0" aria-label="Value in rupees"></td>
   <td class="del"><button type="button" data-del aria-label="Delete row">✕</button></td></tr>`;
}
function syncCoastRet(){
  if(!acReady)return;
  const el=$('coastRet'),h=$('coastRetHint'),al=allocation();
  if(!al.total){h.textContent='Nominal return on your investments. Add assets in Current Journey to base it on your asset mix.';return;}
  const mix=+al.ret.toFixed(1);
  if(!coastManual&&String(mix)!==el.value){el.value=mix;renderEst();}
  h.innerHTML=coastManual?`Set by you. Your asset mix blends to ${mix}% <button type="button" class="linkbtn" id="coastRetReset">Use asset mix</button>`:`Blended from your asset mix (${mix}%). Edit to override.`;
  const r=$('coastRetReset');if(r)r.onclick=()=>{coastManual=false;syncCoastRet();};
}
function blendedTax(al){   // weight each class's tax rate by its share of the income (return) the portfolio earns
  if(!al.total||!(al.ret>0))return null;
  let t=0;AC_KEYS.forEach(k=>{t+=al.w[k]*AC[k].r/al.ret*AC_TAX[k]*(k==='debt'?1-al.tfDebt:1);});
  return Math.round(t);
}
function syncTax(){
  if(!acReady)return;
  const el=$('tax'),h=$('taxHint'),mix=blendedTax(allocation());
  if(mix===null){h.textContent='';return;}
  if(!taxManual&&String(mix)!==el.value){el.value=mix;renderEst();}
  h.innerHTML=taxManual?`<b>Set by you.</b> Your asset mix blends to ${mix}% <button type="button" class="linkbtn" id="taxReset">Use asset mix</button>`:`<b>Auto: ${mix}%</b>, blended from your asset mix and weighted by the income each asset earns. Edit to override.`;
  const r=$('taxReset');if(r)r.onclick=()=>{taxManual=false;syncTax();};
}
function syncCoastSavings(net){
  const el=$('coastSave'),v=Math.max(0,Math.round(net));
  if(String(v)===el.value)return;
  el.value=v;renderEst();
}
function nwTotalsUpdate(){
  const t=nwTotals();
  $('nwA').textContent=inr(t.assets);$('nwL').textContent=inr(t.liabilities);
  syncCoastSavings(t.net);syncCoastRet();syncTax();scheduleStress();
  $('nwNetV').textContent=(t.net<0?'−':'')+inr(Math.abs(t.net));$('nwNetCr').textContent=(t.net<0?'−':'')+crv(Math.abs(t.net));
}
function renderNw(focusLast){
  let h='<thead><tr><th>Assets</th><th>Value (₹)</th><th></th></tr></thead><tbody>';
  nw.assets.forEach((x,i)=>{if(i&&x.g!==nw.assets[i-1].g)h+='<tr class="gap ga"><td colspan="3"></td></tr>';h+=nwRow('assets',x,i);});
  h+='<tr class="addrow ga"><td colspan="3"><button type="button" class="btn" data-add="assets">+ Add asset</button></td></tr>';
  h+='<tr class="tot ga"><td>Total assets</td><td id="nwA"></td><td></td></tr></tbody>';
  let l='<thead><tr><th>Liabilities</th><th>Value (₹)</th><th></th></tr></thead><tbody>';
  nw.liabs.forEach((x,i)=>{l+=nwRow('liabs',x,i);});
  l+='<tr class="addrow gl"><td colspan="3"><button type="button" class="btn" data-add="liabs">+ Add liability</button></td></tr>';
  l+='<tr class="tot gl"><td>Total liabilities</td><td id="nwL"></td><td></td></tr></tbody>';
  const g='<tbody><tr class="tot grand"><td>Grand total <span class="cr">assets − liabilities</span></td><td><span id="nwNetV"></span><span class="cr" id="nwNetCr"></span></td><td></td></tr></tbody>';
  $('nwTable').innerHTML=h;$('nwLiabTable').innerHTML=l;$('nwGrandTable').innerHTML=g;
  const tb=$('netCard');
  tb.querySelectorAll('tr[data-k]').forEach(tr=>{
    const k=tr.dataset.k,i=+tr.dataset.i;
    tr.querySelectorAll('input').forEach(inp=>inp.oninput=()=>{
      if(inp.dataset.f==='val'){const c=inp.value.replace(/[^0-9.]/g,'').replace(/^(\d*\.\d*)\..*$/,'$1');if(c!==inp.value)inp.value=c;}
      nw[k][i][inp.dataset.f]=inp.value;nwSave();nwTotalsUpdate();});
    tr.querySelector('[data-del]').onclick=()=>{nw[k].splice(i,1);nwSave();renderNw();};
  });
  tb.querySelectorAll('[data-add]').forEach(b=>b.onclick=()=>{
    const k=b.dataset.add;
    nw[k].push(k==='assets'?{name:'',val:'',g:nw.assets.length?nw.assets[nw.assets.length-1].g:0}:{name:'',val:''});
    nwSave();renderNw(k);
  });
  nwTotalsUpdate();
  if(focusLast){const rows=tb.querySelectorAll(`tr[data-k="${focusLast}"]`);const r=rows[rows.length-1];if(r)r.querySelector('input').focus();}
}
renderNw();

/* ===== Stress testing tab ===== */
var stRaf=0,stDirty=true,stAnimKey='';
function scheduleStress(){
  const panel=document.getElementById('tab-stress');
  if(!panel||panel.hidden){stDirty=true;return;}
  if(stRaf)return;
  stRaf=requestAnimationFrame(()=>{stRaf=0;stDirty=false;renderStressTest();});
}

/* asset classes: nominal ₹ return %, volatility %, colour */
const AC={
  eqIn:{n:'Indian equity',r:12,v:18,c:'#8b8ff0'},
  eqFx:{n:'Foreign equity',r:11,v:16,c:'#4fb3ff'},
  debt:{n:'Fixed income',r:7,v:1.5,c:'#2fd36b'},
  gold:{n:'Gold',r:9,v:15,c:'#f5c542'},
  re:{n:'Real estate',r:7,v:9,c:'#ff9a3d'},
  biz:{n:'Business',r:14,v:30,c:'#ff6b9a'},
  oth:{n:'Other',r:8,v:12,c:'#9aa0b5'},
};
const AC_KEYS=Object.keys(AC);
/* effective tax % on the income each class generates in retirement (simplified: LTCG-style 12.5%, fixed income flat 20%, PF/PPF/EPF/VPF/NPS tax-free) */
const TAXFREE_RE=/ ppf | epf | pf | vpf | nps /;   // tax-free fixed income (inside the debt class)
const AC_TAX={eqIn:12.5,eqFx:12.5,gold:12.5,re:12.5,debt:20,biz:25,oth:20};
const CORR={'eqIn|eqFx':.6,'eqIn|debt':.1,'eqIn|gold':-.1,'eqIn|re':.3,'eqIn|biz':.5,'eqIn|oth':.3,
  'eqFx|re':.2,'eqFx|biz':.4,'eqFx|oth':.3,'debt|gold':.1,'debt|re':.1,'debt|oth':.1,
  'gold|re':.1,'gold|oth':.1,'re|biz':.3,'re|oth':.2,'biz|oth':.2};
const corr=(a,b)=>a===b?1:(CORR[a+'|'+b]??CORR[b+'|'+a]??0);
function classify(name){
  const s=' '+String(name).toLowerCase().replace(/[^a-z0-9&]+/g,' ')+' ';
  if(/ business | startup | private /.test(s))return'biz';
  if(/ gold | sgb | silver /.test(s))return'gold';
  if(/ land | estate | house | flat | plot | property | apartment | villa | reit /.test(s))return're';
  if(/ fd | rd | pf | ppf | epf | vpf | nps | bond| debt | deposit| savings | cash | liquid | gilt | fixed /.test(s))return'debt';
  const fx=/ us | usa | foreign | intl | international | global | nasdaq | s&p | sp500 | world | overseas /.test(s);
  if(/ equity | stock| share| mf | mutual | fund| etf| index | nifty | sensex /.test(s))return fx?'eqFx':'eqIn';
  if(fx)return'eqFx';
  return'oth';
}
function allocation(){
  const sums={};AC_KEYS.forEach(k=>sums[k]=0);
  const items=[];let total=0,unc=0,tf=0;
  nw.assets.forEach(x=>{const v=parseFloat(x.val)||0;if(v<=0)return;const k=classify(x.name||'');sums[k]+=v;total+=v;if(k==='debt'&&TAXFREE_RE.test(' '+String(x.name||'').toLowerCase().replace(/[^a-z0-9&]+/g,' ')+' '))tf+=v;items.push({name:x.name||'Unnamed item',v,k});if(k==='oth')unc++;});
  if(total<=0)return{total:0};
  const w={};AC_KEYS.forEach(k=>w[k]=sums[k]/total);
  let ret=0,vr=0;
  AC_KEYS.forEach(a=>{ret+=w[a]*AC[a].r;AC_KEYS.forEach(b=>vr+=w[a]*w[b]*AC[a].v*AC[b].v*corr(a,b));});
  // everything except Indian equity, as one sleeve (the historical model resamples real Indian equity years and draws this part normally)
  const wo=1-w.eqIn;let oR=0,oV=0;
  if(wo>1e-9){const ks=AC_KEYS.filter(k=>k!=='eqIn');let v2=0;
    ks.forEach(a=>{oR+=w[a]/wo*AC[a].r;ks.forEach(b=>v2+=w[a]*w[b]/(wo*wo)*AC[a].v*AC[b].v*corr(a,b));});oV=Math.sqrt(Math.max(0,v2));}
  const top=AC_KEYS.reduce((m,k)=>w[k]>w[m]?k:m,AC_KEYS[0]);
  const big=items.reduce((m,x)=>x.v>m.v?x:m,items[0]);
  const hhi=AC_KEYS.reduce((t,k)=>t+w[k]*w[k],0);
  return{total,w,tfDebt:sums.debt>0?tf/sums.debt:0,ret,vol:Math.sqrt(Math.max(0,vr)),oR,oV,top,big,bigShare:big.v/total,hv:w.eqIn+w.eqFx+w.biz,unc,hhi,
    n:AC_KEYS.filter(k=>w[k]>.005).length,score:Math.round((1-hhi)/(1-1/AC_KEYS.length)*10)};
}
acReady=true;syncCoastRet();syncTax();
const pc=x=>Math.round(x*100)+'%';
const WHY={re:'property is illiquid and can’t be sold in small pieces when you need cash',
  biz:'a single business is high-risk and slow to sell',
  eqIn:'one bad year for Indian markets hits most of your wealth at once',
  eqFx:'currency moves and one foreign market drive most of your wealth',
  debt:'fixed income may not beat inflation over a long retirement',
  gold:'gold swings sharply and pays no income',
  oth:'these items are unclassified; rename them so they can be read'};
function allocTag(al){
  if(!al.total)return{t:'none',label:'No assets yet',sub:'Add your assets in the Current Journey tab to see how diversified they are. Until then the defaults below are used.'};
  const tw=al.w[al.top],top=AC[al.top].n;let t,label,sub;
  if(tw>.5){t='conc';label='Concentrated';sub=`${pc(tw)} of your assets is in ${top}: ${WHY[al.top]}.`;}
  else if(al.hv>.75){t='risky';label='Risky';sub=`${pc(al.hv)} is in equity and business. A crash near retirement could force you to sell low; fixed income or gold would cushion it.`;}
  else{t='bal';label='Balanced';sub=`Spread across ${al.n} asset classes; the largest is ${top} at ${pc(tw)}.`;
    if(tw>.4)sub+=' Keeping any one class under 40% would make the mix sturdier.';
    else if(al.w.eqFx<.01&&al.w.eqIn>.1)sub+=' No foreign equity yet: a global slice would reduce India-only risk.';}
  if(al.bigShare>.35&&al.big.k!=='debt'&&(t!=='conc'||al.bigShare<tw-.01))sub+=` “${al.big.name}” alone is ${pc(al.bigShare)} of your assets.`;
  if(al.unc)sub+=` ${al.unc} item${al.unc>1?'s are':' is'} unclassified (counted as Other): include a word like “FD”, “Gold”, “Equity US” or “Real estate” in the name.`;
  return{t,label,sub};
}

/* state */
const ST_DEFAULT={sc:'base',model:'hist',hc:'6',man:{},sip:'',step:'',guard:false,view:'nw',mode:'today',
  exp:[{name:'Child’s education',cost:'',age:''},{name:'Home renovation',cost:'',age:''}],
  inc:[{name:'Rental income',amt:'',start:'',end:'',idx:true},{name:'Pension',amt:'',start:'',end:'',idx:false}]};
let st=null;
try{const j=JSON.parse(localStorage.getItem('stressTest')||'null');if(j&&Array.isArray(j.exp)&&Array.isArray(j.inc))st={...JSON.parse(JSON.stringify(ST_DEFAULT)),...j};}catch(_){}
if(!st)st=JSON.parse(JSON.stringify(ST_DEFAULT));
if(!st.man||typeof st.man!=='object')st.man={};
function stSave(){try{localStorage.setItem('stressTest',JSON.stringify(st));}catch(_){}}

const SLIDERS=[
  {k:'ret',label:'Expected return',u:'%',min:3,max:16,step:.1,hint:'Average yearly return. Default from your asset mix.'},
  {k:'vol',label:'Volatility',u:'%',min:0,max:35,step:.5,hint:'How far a typical year strays from the average. Default from your asset mix.'},
  {k:'infl',label:'Inflation',u:'%',min:2,max:12,step:.1,hint:'Raises spending, expenses and linked income each year.'},
  {k:'life',label:'Life expectancy',u:' yrs',min:61,max:105,step:1,hint:'The plan must last until this age.'},
  {k:'crash',label:'Crash at retirement',u:'%',min:-40,max:0,step:1,hint:'Sequence risk: force a loss in the first year(s) after you retire.'},
  {k:'crashYrs',label:'Crash length',u:' yr',min:1,max:3,step:1,hint:'How many yrs in a row the crash lasts.'},
];
const histOn=()=>!!HIST&&st.model==='hist';
const PRESETS=[
  {id:'base',name:'Baseline',tip:'Your plan as entered: return and volatility from your asset mix, inflation from FI Number, no forced crash.',d:()=>({})},
  {id:'crash',name:'Crash at retirement',tip:'Sequence-of-returns test: markets fall 30% a year for the first 2 yrs after you retire, then return to normal.',d:()=>({crash:-30,crashYrs:2})},
  {id:'infl',name:'High inflation',tip:'Inflation 3 percentage points higher than baseline, so spending, expenses and linked income grow faster.',d:b=>({infl:+Math.min(12,b.infl+3).toFixed(1)})},
  {id:'lowret',name:'Low returns',tip:'Expected return 3 percentage points lower than baseline (minimum 3%), for a long stretch of weak markets.',d:b=>({ret:+Math.max(3,b.ret-3).toFixed(1)})},
  {id:'long',name:'Long life',tip:'You live to 100 (105 if already 100 or more), so the money has to last longer.',d:b=>({life:b.life>=100?105:100})},
  {id:'r2008',hist:1,name:'2008 crash + stagflation',tip:'Replays 2008–2013 as it happened: a 52% fall, a rebound, then six yrs of 8–12% inflation. Starts the year you retire.',d:()=>({replay:'GFC_2008_STAGFLATION'})},
  {id:'r2000',hist:1,name:'2000–03 dot-com bear',tip:'Replays 2000–2003 as it happened: two down yrs in a row, then a sharp recovery. Starts the year you retire.',d:()=>({replay:'DOTCOM_MULTI_YEAR_GRIND'})},
  {id:'r2018',hist:1,name:'2018–21 slowdown + COVID',tip:'Replays 2018–2021 as it happened, including the COVID shock. Uses large-cap returns and CPI. Starts the year you retire.',d:()=>({replay:'SMALLCAP_BEAR_PLUS_COVID'})},
  {id:'r1995',hist:1,name:'1995–2002 lost decade',tip:'Replays 1995–2002 as it happened: high inflation and choppy equity returns. Starts the year you retire.',d:()=>({replay:'POST_1994_REAL_LOST_DECADE'})},
  {id:'worst',name:'All of the above',tip:'Crash, high inflation, low returns and long life all at once: the harshest test.',d:b=>({crash:-30,crashYrs:2,infl:+Math.min(12,b.infl+3).toFixed(1),ret:+Math.max(3,b.ret-3).toFixed(1),life:b.life>=100?105:100})},
];
let stAl=null;   // allocation used by the current render
const presetsOn=()=>PRESETS.filter(p=>!p.hist||histOn());
// Indian-equity share and the parametric rest-of-portfolio, for the historical model (no assets yet: assume 60% equity, rest fixed income)
function histMix(al){return al&&al.total?{wEq:al.w.eqIn,oR:al.oR,oV:al.oV}:{wEq:.6,oR:AC.debt.r,oV:AC.debt.v};}
function stBase(al){
  const b={infl:isNaN(est.infl)?6:+est.infl,life:Math.min(105,Math.max(85,est.retAge+5)),crash:0,crashYrs:1};
  if(histOn()){   // level and spread come from real Indian history for the equity part
    const m=histMix(al),hc=n0(st.hc)/100;
    b.ret=+(100*m.wEq*(HIST.eqMean-hc)+(1-m.wEq)*m.oR).toFixed(1);
    b.vol=+Math.hypot(100*m.wEq*HIST.eqSd,(1-m.wEq)*m.oV).toFixed(1);
  }else{b.ret=al.total?+al.ret.toFixed(1):10;b.vol=al.total?+al.vol.toFixed(1):12;}
  return b;
}
function stValues(base){
  const P=presetsOn().find(x=>x.id===st.sc)||PRESETS[0];
  const v={...base,...P.d(base),...st.man};
  v.life=Math.min(105,Math.max(est.retAge+1,v.life));
  return v;
}
const n0=v=>{const x=parseFloat(v);return isNaN(x)?0:x;};
const i0=v=>{const x=parseInt(v,10);return isNaN(x)?null:x;};
function stParams(v){
  return{age:est.age,retAge:est.retAge,monthly:est.monthly,lifeChg:est.life||0,tax:est.tax||0,
    start:Math.max(0,nwTotals().net),sip:0,step:0,guard:!!st.guard,
    ret:v.ret,vol:v.vol,infl:v.infl,life:v.life,crash:v.crash,crashYrs:v.crashYrs,
    model:histOn()?'hist':'norm',hc:n0(st.hc)/100,...(()=>{const m=histMix(stAl);return{wEq:m.wEq,oMu:m.oR,oSd:m.oV};})(),
    replay:histOn()&&v.replay&&HIST.tpl[v.replay]?HIST.tpl[v.replay].seq:null,
    inc:st.inc.map(x=>{const s=i0(x.start),e=i0(x.end);return{amt:n0(x.amt),start:s===null?est.age:s,end:e===null?200:e,idx:x.idx!==false};}).filter(x=>x.amt>0&&x.end>=x.start),
    exp:st.exp.map(x=>({cost:n0(x.cost),age:i0(x.age)})).filter(x=>x.cost>0&&x.age!==null)};
}

/* controls */
function buildStress(){
  $('stSliders').innerHTML=SLIDERS.map(s=>`<div class="sl" id="sl_${s.k}"><div class="sl-h"><label for="s_${s.k}">${s.label}</label><b id="v_${s.k}"></b></div>
    <input type="range" id="s_${s.k}" min="${s.min}" max="${s.max}" step="${s.step}"><div class="hint">${s.hint}</div></div>`).join('');
  SLIDERS.forEach(s=>$('s_'+s.k).addEventListener('input',e=>{st.man[s.k]=+e.target.value;stSave();scheduleStress();}));
  const numIn=(id,key)=>{const el=$(id);el.value=st[key];el.addEventListener('input',()=>{const c=numClean(el.value);if(c!==el.value)el.value=c;st[key]=el.value;stSave();scheduleStress();});};
  numIn('stHc','hc');
  $('stGuard').checked=!!st.guard;
  $('stGuard').onchange=()=>{st.guard=$('stGuard').checked;stSave();scheduleStress();};
  const seg=(id,key)=>$(id).querySelectorAll('button').forEach(b=>b.onclick=()=>{st[key]=b.dataset.v;stSave();stAnimKey='';scheduleStress();});
  seg('stView','view');seg('stMode','mode');
  $('stModel').querySelectorAll('button').forEach(b=>b.onclick=()=>{st.model=b.dataset.v==='norm'||!HIST?'norm':'hist';st.man={};if(st.model==='norm'&&(PRESETS.find(x=>x.id===st.sc)||{}).hist)st.sc='base';stSave();stAnimKey='';scheduleStress();});
  renderEv();
}
const numClean=v=>v.replace(/[^0-9.]/g,'').replace(/^(\d*\.\d*)\..*$/,'$1');
const intClean=v=>v.replace(/[^0-9]/g,'').slice(0,3);
function renderChipsSt(){
  const edited=Object.keys(st.man).length>0;
  const chip=p=>`<button type="button" class="chip sc ${st.sc===p.id?'on':''}" data-sc="${p.id}" data-tip="${esc(p.tip)}" aria-label="${esc(p.name+'. '+p.tip)}"><b>${p.name}</b>${st.sc===p.id&&edited?'<small>edited</small>':''}</button>`;
  const all=presetsOn(),ms=all.filter(p=>p.hist),sc=all.filter(p=>!p.hist);
  $('scChips').innerHTML=`<div class="chips">${sc.map(chip).join('')}</div>`+(ms.length?`<label class="ms-label">Historical milestones</label><div class="chips">${ms.map(chip).join('')}</div>`:'');
  $('scChips').querySelectorAll('[data-sc]').forEach(b=>b.onclick=()=>{st.sc=b.dataset.sc;st.man={};stSave();scheduleStress();});
}

/* large expenses & income grids */
function evRow(kind,x,i){
  const t=(f,v,mode,ph,lab)=>`<td><input type="text" ${mode?`inputmode="${mode}" data-n="${mode}"`:''} autocomplete="off" data-f="${f}" value="${esc(v??'')}" placeholder="${ph}" aria-label="${lab}"></td>`;
  const del=`<td class="del"><button type="button" data-del aria-label="Delete row">✕</button></td>`;
  if(kind==='exp')return `<tr class="gl" data-k="exp" data-i="${i}">${t('name',x.name,'','Expense','Expense name')}${t('cost',x.cost,'decimal','0','Cost in today’s rupees')}${t('age',x.age,'numeric','Age','Age when it happens')}${del}</tr>`;
  return `<tr class="ga" data-k="inc" data-i="${i}">${t('name',x.name,'','Income','Income name')}${t('amt',x.amt,'decimal','0','Amount per year in today’s rupees')}${t('start',x.start,'numeric','Now','From age')}${t('end',x.end,'numeric','End','To age')}
    <td class="chk"><input type="checkbox" data-f="idx" ${x.idx!==false?'checked':''} aria-label="Grows with inflation"></td>${del}</tr>`;
}
function renderEv(focus){
  $('expTable').innerHTML='<thead><tr><th>Expense</th><th>Cost today (₹)</th><th>At age</th><th></th></tr></thead><tbody>'+
    st.exp.map((x,i)=>evRow('exp',x,i)).join('')+'<tr class="addrow gl"><td colspan="4"><button type="button" class="btn" data-add="exp">+ Add expense</button></td></tr></tbody>';
  $('incTable').innerHTML='<thead><tr><th>Income</th><th>₹ per year (today)</th><th>From age</th><th>To age</th><th>Grows with inflation</th><th></th></tr></thead><tbody>'+
    st.inc.map((x,i)=>evRow('inc',x,i)).join('')+'<tr class="addrow ga"><td colspan="6"><button type="button" class="btn" data-add="inc">+ Add income</button></td></tr></tbody>';
  ['expTable','incTable'].forEach(id=>{
    const tb=$(id);
    tb.querySelectorAll('tr[data-k]').forEach(tr=>{
      const k=tr.dataset.k,i=+tr.dataset.i;
      tr.querySelectorAll('input').forEach(inp=>{
        const ev=inp.type==='checkbox'?'change':'input';
        inp.addEventListener(ev,()=>{
          if(inp.type==='checkbox')st[k][i].idx=inp.checked;
          else{
            if(inp.dataset.n){const c=inp.dataset.n==='numeric'?intClean(inp.value):numClean(inp.value);if(c!==inp.value)inp.value=c;}
            st[k][i][inp.dataset.f]=inp.value;
          }
          stSave();scheduleStress();
        });
      });
      tr.querySelector('[data-del]').onclick=()=>{st[k].splice(i,1);stSave();renderEv();scheduleStress();};
    });
    tb.querySelectorAll('[data-add]').forEach(b=>b.onclick=()=>{
      const k=b.dataset.add;
      st[k].push(k==='exp'?{name:'',cost:'',age:''}:{name:'',amt:'',start:'',end:'',idx:true});
      stSave();renderEv(k);scheduleStress();
    });
  });
  if(focus){const rows=document.querySelectorAll(`tr[data-k="${focus}"]`);const r=rows[rows.length-1];if(r)r.querySelector('input').focus();}
}
function evWarnings(p){
  const ew=[],iw=[];
  st.exp.forEach(x=>{const a=i0(x.age);if(n0(x.cost)>0&&a!==null&&(a<p.age||a>=p.life))ew.push(`${x.name||'expense'} at age ${a}`);
    if(n0(x.cost)>0&&a===null)ew.push(`${x.name||'expense'} (no age)`);});
  st.inc.forEach(x=>{const s=i0(x.start),e=i0(x.end);if(n0(x.amt)>0&&s!==null&&e!==null&&e<s)iw.push(`${x.name||'income'} (end age before start age)`);});
  $('expWarn').textContent=ew.length?`Not counted (outside age ${p.age}–${p.life-1}): ${ew.join(', ')}.`:'';
  $('incWarn').textContent=iw.length?`Not counted: ${iw.join(', ')}.`:'';
}

/* main render */
let lastSuccess=null,successAnim=null;
function renderStressTest(){
  const err=validEst();
  const al=allocation(),tag=allocTag(al);stAl=al;const base=stBase(al),v=stValues(base);
  // allocation tag
  $('allocTag').className='tag '+tag.t;$('allocTag').textContent=tag.label;$('allocSub').textContent=tag.sub;
  $('allocBar').innerHTML=al.total?AC_KEYS.filter(k=>al.w[k]>0).map(k=>`<i style="width:${al.w[k]*100}%;background:${AC[k].c}" title="${AC[k].n} ${pc(al.w[k])}"></i>`).join(''):'';
  $('allocLegend').innerHTML=al.total?AC_KEYS.filter(k=>al.w[k]>0).map(k=>`<span><i style="background:${AC[k].c}"></i>${AC[k].n} ${pc(al.w[k])}</span>`).join('')+
    `<span>· return ${al.ret.toFixed(1)}%, volatility ${al.vol.toFixed(1)}%, diversity ${al.score}/10</span>`:'';
  renderChipsSt();
  // sliders
  SLIDERS.forEach(s=>{
    const el=$('s_'+s.k);
    if(s.k==='life')el.min=Math.min(105,est.retAge+1);
    if(s.k==='ret')el.max=histOn()?25:16;   // real Indian equity has averaged ~20% a year
    if(document.activeElement!==el||+el.value!==v[s.k])el.value=v[s.k];
    const lo=+el.min,hi=+el.max;el.style.setProperty('--p',((v[s.k]-lo)/(hi-lo||1)*100)+'%');
    $('v_'+s.k).textContent=(s.k==='crash'&&v.crash===0)?'None':(+v[s.k].toFixed(s.step<1?1:0))+s.u+(s.k==='crashYrs'&&v[s.k]>1?'s':'');
    $('sl_'+s.k).classList.toggle('changed',v[s.k]!==base[s.k]);
    $('sl_'+s.k).classList.toggle('off',s.k==='crashYrs'&&v.crash===0);
  });
  $('stView').querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.v===st.view));
  $('stMode').querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.v===st.mode));
  $('stModel').querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',b.dataset.v===(histOn()?'hist':'norm')));
  $('stHcWrap').hidden=!histOn();
  $('stModelNote').textContent=histOn()
    ?`Each simulated year is a real Indian year (${HIST.y0}–${HIST.y1}, ${HIST.n} yrs): Sensex return with ${INDIA_HISTORY.triAdjPct||0}% dividends added, plus that year's CPI. Equity averaged ${(HIST.eqMean*100).toFixed(1)}% a year in that window, well above the 12% assumed in Normal mode, so a haircut of ${n0(st.hc)} points a year is taken off it (change it below). Only Indian equity uses history; the rest of your mix still uses the assumed return and volatility. “Today’s ₹” is approximate because inflation varies by path.`
    :'Each year’s return is a random draw from a bell curve using the return and volatility below, with one fixed inflation rate.';
  if(err){
    $('stErr').textContent='Fix the inputs in the FI Number tab first: '+err;
    ['stChart','stKpis','scTable','stLegend','stTip','stVerdict'].forEach(id=>$(id).innerHTML='');$('stSuccess').textContent='–';
    $('ringFg').style.strokeDashoffset=RING_C;return;
  }
  $('stErr').textContent='';
  const p=stParams(v);
  evWarnings(p);
  const R=mcRun(p,{trials:1000,full:true});
  R.target=estimate(est).corpus;
  $('stFrom').innerHTML=`<b>Using:</b> age ${est.age} → retire at ${est.retAge} · spending ${inr(est.monthly)}/month today${est.life?` (${est.life>0?'+':''}${est.life}% lifestyle)`:''} · tax ${est.tax||0}% (FI Number) · starting net worth ${inr(p.start)} (Current Journey) · FI target ${crv(R.target)}.`;
  renderGlance(R,p);
  drawSt(R,p);
  renderKpis(R,p);
  renderScenTable(base,v);
}
const RING_C=2*Math.PI*52;
const sPct=s=>Math.floor(s*100+1e-9);
function rateColor(s){return s>=.85?'var(--good)':s>=.7?'var(--warn)':'var(--bad)';}
function renderGlance(R,p){
  const s=R.success,col=rateColor(s);
  $('stGlance').style.setProperty('--rc',col);
  $('ringFg').style.strokeDashoffset=RING_C*(1-s);
  const el=$('stSuccess'),target=sPct(s);
  if(successAnim){try{successAnim.stop()}catch(_){}successAnim=null;}
  const reduce=matchMedia('(prefers-reduced-motion:reduce)').matches;
  if(lastSuccess!==null&&lastSuccess!==target&&!reduce&&window.Motion&&Motion.animate)
    successAnim=Motion.animate(lastSuccess,target,{duration:.6,ease:'easeOut',onUpdate:n=>el.textContent=Math.round(n)+'%'});
  else el.textContent=target+'%';
  lastSuccess=target;
  const z=R.p10.findIndex((b,t)=>p.age+t>p.retAge&&b<=0);
  const head=s>=.85?'Robust: your plan survives most market paths.':s>=.7?'Fragile: it works on most paths, but bad luck can sink it.':'At risk: money runs out on many paths.';
  let det=z>0?`In the worst 10% of paths, money runs out by age ${p.age+z}.`:`Even in the worst 10% of paths, money lasts to age ${p.life}.`;
  if(R.depMed!==null&&s<1)det+=` Paths that fail run out at age ${R.depMed} (median).`;
  $('stVerdict').innerHTML=`${head}<small>${det}</small>`;
}
function renderKpis(R,p){
  const today=st.mode==='today',DN=Math.pow(1+p.infl/100,R.N),d=x=>today?x/DN:x;
  let spend=0,tax=0,inc=0;
  R.det.rows.forEach(r=>{const f=today?r.F:1;if(!r.pre){spend+=(r.living+r.one)/f;tax+=r.tax/f;}inc+=r.inc/f;});
  const K=[
    [sPct(R.success)+'%','Success rate',true],
    [crv(d(R.e10)),'10th pct balance at '+p.life],
    [crv(d(R.e50)),'Median balance at '+p.life],
    [crv(d(R.e90)),'90th pct balance at '+p.life],
    [crv(spend),'Lifetime spending'],
    [crv(tax),'Lifetime tax'],
    [R.depMed===null?'Never':'Age '+R.depMed,'Median run-out age (failed paths)'],
    [p.guard?R.avgCuts.toFixed(1):'Off','Avg guardrail cuts'],
  ];
  $('stKpis').innerHTML=K.map(([v,k,h])=>`<div class="kpi${h?' hero':''}"><div class="kv">${v}</div><div class="kk">${k}</div></div>`).join('');
}
function renderScenTable(base,cur){
  const today=st.mode==='today';
  const rows=[{name:'Your current settings',v:cur,on:true}].concat(presetsOn().map(P=>({name:P.name,v:(()=>{const x={...base,...P.d(base)};x.life=Math.min(105,Math.max(est.retAge+1,x.life));return x;})()})));
  let h='<thead><tr><th>Scenario</th><th>Return</th><th>Inflation</th><th>Life to</th><th>Crash</th><th>Success</th><th>10th pct</th><th>Median</th><th>90th pct</th><th>Runs out (median)</th></tr></thead><tbody>';
  rows.forEach(r=>{
    const p=stParams(r.v),R=mcRun(p,{trials:1000}),D=today?Math.pow(1+p.infl/100,R.N):1;
    h+=`<tr class="${r.on?'on':''}"><td>${r.name}</td><td>${r.v.ret}%</td><td>${r.v.infl}%</td><td>${r.v.life}</td><td>${r.v.crash?`${r.v.crash}% × ${r.v.crashYrs}`:(r.v.replay?'Replay':'–')}</td>
      <td><b style="color:${rateColor(R.success)}">${sPct(R.success)}%</b></td><td>${cr(R.e10/D)}</td><td>${cr(R.e50/D)}</td><td>${cr(R.e90/D)}</td><td>${R.depMed===null?'–':'Age '+R.depMed}</td></tr>`;
  });
  $('scTable').innerHTML=h+'</tbody>';
}

/* chart */
const CW=760,CH=340,CM={l:58,r:18,t:18,b:34};
let stCtx=null,stTipAge=null,stAnims=[];
function drawSt(R,p){
  const cs=getComputedStyle(document.documentElement),V=n=>cs.getPropertyValue(n).trim();
  const pw=CW-CM.l-CM.r,ph=CH-CM.t-CM.b,N=R.N,a0=p.age,a1=p.age+N;
  const today=st.mode==='today',i=p.infl/100,D=t=>today?Math.pow(1+i,t):1;
  const x=a=>CM.l+(a-a0)/((a1-a0)||1)*pw;
  const view=st.view;
  const ser=arr=>arr.map((b,t)=>b/D(t));
  const P10=ser(R.p10),P50=ser(R.p50),P90=ser(R.p90),B=ser(R.det.bal);
  const tgt=R.target/(today?Math.pow(1+i,p.retAge-p.age):1);
  const cf=R.det.rows.map((r,t)=>{const f=D(t);if(r.pre)return{age:r.age,pre:true,contrib:r.contrib/f,one:r.one/f};
    const spend=(r.living+r.one)/f,inc=Math.min(r.inc/f,spend);return{age:r.age,spend,inc,port:spend-inc,tax:r.tax/f,one:r.one/f,cut:r.cut};});
  let ymax;
  if(view==='cf')ymax=Math.max(1e5,...cf.map(c=>c.pre?Math.max(c.contrib,c.one):c.spend+c.tax));
  else ymax=Math.max(1e6,...P90,...B,p.retAge<a1?tgt:0);
  ymax*=1.08;
  const y=v=>CM.t+ph-Math.max(0,Math.min(v,ymax))/ymax*ph;
  const line=arr=>'M'+arr.map((b,t)=>x(a0+t).toFixed(1)+','+y(b).toFixed(1)).join('L');
  const fmt=v=>ymax<2e6?(v/1e5).toFixed(v<1e5&&v>0?1:0)+'L':cr(v);
  let s=`<defs><clipPath id="stClip"><rect x="${CM.l}" y="${CM.t}" width="${pw}" height="${ph}"/></clipPath></defs>`;
  for(let k=0;k<=5;k++){const v=ymax*k/5,yy=y(v);s+=`<line x1="${CM.l}" x2="${CW-CM.r}" y1="${yy}" y2="${yy}" stroke="${V('--line')}"/><text x="${CM.l-6}" y="${yy+4}" font-size="11" text-anchor="end" fill="${V('--mute')}">${fmt(v)}</text>`;}
  const step=Math.max(1,Math.ceil(N/14));
  for(let a=a0;a<=a1;a+=step)s+=`<text x="${x(a)}" y="${CH-12}" font-size="11" text-anchor="middle" fill="${V('--mute')}">${a}</text>`;
  s+=`<text x="12" y="${CM.t+ph/2}" font-size="11" fill="${V('--mute')}" transform="rotate(-90 12 ${CM.t+ph/2})" text-anchor="middle">${view==='cf'?'Per year':'Balance'} (${ymax<2e6?'₹ lakh':'₹ Cr'}${today?', today’s ₹':''})</text>`;
  if(p.retAge>a0&&p.retAge<a1)s+=`<line x1="${x(p.retAge)}" x2="${x(p.retAge)}" y1="${CM.t}" y2="${CM.t+ph}" stroke="${V('--mute')}" stroke-dasharray="3 4" opacity=".7"/><text x="${x(p.retAge)+5}" y="${CM.t+11}" font-size="10.5" fill="${V('--mute')}">Retire ${p.retAge}</text>`;
  let legend='';
  const lg=(c,t,dash)=>`<span><i style="background:${c};${dash?'height:0;border-top:2px dashed '+c+';background:none':''}"></i>${t}</span>`;
  if(view==='cf'){
    const bw=Math.max(2,pw/(N||1)*.62);
    cf.forEach(c=>{const cx=x(c.age+.5)-bw/2;
      if(c.pre){if(c.one>0)s+=`<rect data-bar x="${cx}" y="${y(c.one)}" width="${bw}" height="${y(0)-y(c.one)}" fill="${V(`--warn`)}" opacity=".55"/>`;if(c.contrib>0)s+=`<rect data-bar x="${cx}" y="${y(c.contrib)}" width="${bw}" height="${y(0)-y(c.contrib)}" fill="${V('--mute')}" opacity=".45"/>`;}
      else{
        if(c.inc>0)s+=`<rect data-bar x="${cx}" y="${y(c.inc)}" width="${bw}" height="${y(0)-y(c.inc)}" fill="${V('--good')}" opacity=".85"/>`;
        if(c.port>0)s+=`<rect data-bar x="${cx}" y="${y(c.inc+c.port)}" width="${bw}" height="${y(c.inc)-y(c.inc+c.port)}" fill="${V('--accent-fill')}"/>`;
      }
      if(c.one>0)s+=`<path data-pop d="M${x(c.age+.5)},${y(c.pre?Math.max(c.contrib,c.one):c.spend)-16} l5,5 l-5,5 l-5,-5z" fill="${V('--warn')}"><title>Large expense at ${c.age}</title></path>`;
    });
    const post=cf.filter(c=>!c.pre);
    if(post.length){
      const pl=k=>'M'+post.map(c=>x(c.age+.5).toFixed(1)+','+y(c[k]).toFixed(1)).join('L');
      s+=`<path data-draw d="${pl('spend')}" fill="none" stroke="${V('--ink')}" stroke-width="2"/>`;
      s+=`<path data-draw d="${pl('tax')}" fill="none" stroke="${V('--warn')}" stroke-width="2" stroke-dasharray="2 4" stroke-linecap="round"/>`;
    }
    legend=lg(V('--mute'),'SIP contributions')+lg(V('--good'),'Covered by income')+lg(V('--accent-fill'),'Withdrawn from portfolio')+lg(V('--ink'),'Total spending')+lg(V('--warn'),'Tax on withdrawals',true)+`<span>◆ large expense</span><span>· steady-return path</span>`;
  }else{
    if(view==='paths'){
      s+=`<g clip-path="url(#stClip)" opacity=".32">`+R.samples.map(sm=>`<path d="${line(ser(sm))}" fill="none" stroke="${V('--mute')}" stroke-width="1"/>`).join('')+'</g>';
    }else{
      s+=`<path data-fade d="${line(P90)}L${P10.map((b,t)=>x(a0+t).toFixed(1)+','+y(b).toFixed(1)).reverse().join('L')}Z" fill="${V('--accent')}" opacity=".14"/>`;
      s+=`<path data-draw d="${line(B)}" fill="none" stroke="${V('--mute')}" stroke-width="1.6" stroke-dasharray="5 4"/>`;
    }
    if(p.retAge<a1){const tx=Math.max(CM.l,x(p.retAge));s+=`<line x1="${tx}" x2="${CW-CM.r}" y1="${y(tgt)}" y2="${y(tgt)}" stroke="${V('--warn')}" stroke-width="1.4" stroke-dasharray="6 4" opacity=".9"/><text x="${CW-CM.r-4}" y="${y(tgt)-5}" font-size="10.5" text-anchor="end" fill="${V('--warn')}">FI target ${cr(tgt)} Cr</text>`;}
    s+=`<g clip-path="url(#stClip)"><path data-draw d="${line(P90)}" fill="none" stroke="${V('--good')}" stroke-width="2"/>
      <path data-draw d="${line(P50)}" fill="none" stroke="${V('--accent')}" stroke-width="2.8"/>
      <path data-draw d="${line(P10)}" fill="none" stroke="${V('--bad')}" stroke-width="2"/></g>`;
    p.exp.forEach(e=>{if(e.age>=a0&&e.age<a1)s+=`<path data-pop d="M${x(e.age)},${CM.t+ph-12} l6,6 l-6,6 l-6,-6z" fill="${V('--warn')}"><title>Large expense at ${e.age}</title></path>`;});
    legend=lg(V('--good'),'90th percentile')+lg(V('--accent'),'Median (50th)')+lg(V('--bad'),'10th percentile')+(view==='nw'?lg(V('--mute'),'Steady-return path',true)+`<span><i style="background:${V('--accent')};opacity:.3;height:10px"></i>10–90th range</span>`:`<span><i style="background:${V('--mute')};opacity:.5"></i>80 sample paths</span>`)+lg(V('--warn'),'FI target',true)+'<span>◆ large expense</span>';
  }
  s+=`<line id="stCursor" y1="${CM.t}" y2="${CM.t+ph}" stroke="${V('--accent')}" stroke-dasharray="4 3" opacity="0"/>`;
  s+=`<rect id="stHit" x="${CM.l}" y="${CM.t}" width="${pw}" height="${ph}" fill="transparent"/>`;
  $('stChart').innerHTML=s;$('stLegend').innerHTML=legend;
  stCtx={R,p,x,a0,a1,P10,P50,P90,B,cf,view,today};
  const key=view+'|'+st.mode+'|'+N;
  if(key!==stAnimKey){stAnimKey=key;animateSt();}
  if(stTipAge===null||stTipAge<a0||stTipAge>a1-1)stTipAge=Math.min(a1-1,Math.max(a0,p.retAge));
  showStTip(stTipAge);
  const hit=$('stHit');
  const fromEvt=ev=>{const rc=$('stChart').getBoundingClientRect();const cx=ev.touches?ev.touches[0].clientX:ev.clientX;
    const px=(cx-rc.left)/rc.width*CW;let a=Math.floor(a0+(px-CM.l)/pw*(a1-a0));a=Math.min(a1-1,Math.max(a0,a));stTipAge=a;showStTip(a);};
  hit.onmousemove=fromEvt;hit.onclick=fromEvt;hit.ontouchstart=fromEvt;hit.ontouchmove=fromEvt;
}
function animateSt(){
  stAnims.forEach(a=>{try{a.stop()}catch(_){}});stAnims=[];
  const M=window.Motion;
  if(!M||!M.animate||matchMedia('(prefers-reduced-motion:reduce)').matches)return;
  document.querySelectorAll('#stChart [data-draw]').forEach((el,i)=>{
    el.setAttribute('pathLength','1');el.style.strokeDasharray=el.getAttribute('stroke-dasharray')?'':'1';
    if(!el.getAttribute('stroke-dasharray'))stAnims.push(M.animate(el,{strokeDashoffset:[1,0]},{duration:1,delay:i*.1,ease:'easeInOut'}));
    else stAnims.push(M.animate(el,{opacity:[0,1]},{duration:.6,delay:.3}));
  });
  document.querySelectorAll('#stChart [data-fade], #stChart g[opacity]').forEach(el=>stAnims.push(M.animate(el,{opacity:[0,+el.getAttribute('opacity')]},{duration:.8})));
  document.querySelectorAll('#stChart rect[data-bar]').forEach((el,i)=>{
    el.style.transformBox='fill-box';el.style.transformOrigin='bottom';
    stAnims.push(M.animate(el,{transform:['scaleY(0)','scaleY(1)']},{duration:.45,delay:i*.012,ease:'easeOut'}));
  });
  document.querySelectorAll('#stChart [data-pop]').forEach((el,i)=>{
    el.style.transformBox='fill-box';el.style.transformOrigin='center';
    stAnims.push(M.animate(el,{transform:['scale(0)','scale(1)'],opacity:[0,1]},{duration:.4,delay:.8+i*.08,type:'spring',stiffness:300,damping:14}));
  });
}
function showStTip(age){
  if(!stCtx)return;
  const {x,a0,P10,P50,P90,B,cf,view,R,p}=stCtx,t=age-a0;
  const cur=$('stCursor');if(cur){const nx=view==='cf'?x(age+.5):x(age);cur.setAttribute('x1',nx);cur.setAttribute('x2',nx);cur.setAttribute('opacity',1);}
  const unit=stCtx.today?' (today’s ₹)':' (future ₹)';
  const ph=age<p.retAge?'saving':'retired';
  if(view==='cf'){
    const c=cf[t];if(!c){$('stTip').textContent='';return;}
    $('stTip').innerHTML=c.pre?`<b>Age ${age}</b> · ${ph} — SIP ${inr(c.contrib)}${c.one?` · large expense ${inr(c.one)}`:''}${unit}`
      :`<b>Age ${age}</b> · ${ph} — spending ${inr(c.spend)} = income ${inr(c.inc)} + portfolio ${inr(c.port)} · tax ${inr(c.tax)}${c.one?` · incl. large expense ${inr(c.one)}`:''}${c.cut?' · <span style="color:var(--warn)">guardrail cut</span>':''}${unit}`;
    return;
  }
  $('stTip').innerHTML=`<b>Age ${age}</b> · ${ph} — start-of-year balance${unit}: 90th ${crv(P90[t])} · <b>median ${crv(P50[t])}</b> · 10th <span style="color:${P10[t]<=0?'var(--bad)':'inherit'}">${crv(P10[t])}</span><br>Steady-return path: ${crv(B[t])}`;
}

/* run stress test: replay the simulation with animated chart + numbers */
let stRunTok=0;
function runStressAnim(){
  const btn=$('stRun');
  if(validEst()||!stCtx)return;
  const tok=++stRunTok,svg=$('stChart');
  stAnims.forEach(a=>{try{a.stop()}catch(_){}});stAnims=[];
  const {a0,a1,R}=stCtx;
  const reduce=matchMedia('(prefers-reduced-motion:reduce)').matches;
  const kv=[...document.querySelectorAll('#stKpis .kv')],fin=kv.map(e=>e.textContent);
  const ring=$('ringFg'),sEl=$('stSuccess'),sT=sPct(R.success),rFin=RING_C*(1-R.success);
  const done=()=>{svg.style.clipPath='';ring.style.transition='';ring.style.strokeDashoffset=rFin;sEl.textContent=sT+'%';kv.forEach((e,i)=>e.textContent=fin[i]);btn.disabled=false;btn.textContent='↻ Run again';showStTip(Math.min(a1-1,Math.max(a0,stCtx.p.retAge)));};
  if(reduce){done();return;}
  btn.disabled=true;btn.textContent='Running…';
  ring.style.transition='none';
  const D=3200,t0=performance.now(),ease=t=>1-Math.pow(1-t,3);
  const step=now=>{
    if(tok!==stRunTok)return;
    const t=Math.min(1,(now-t0)/D),e=ease(t);
    svg.style.clipPath=`inset(0 ${(1-e)*100}% 0 0)`;
    const age=Math.min(a1-1,a0+Math.floor(e*(a1-a0)));stTipAge=age;showStTip(age);
    sEl.textContent=Math.round(sT*e)+'%';ring.style.strokeDashoffset=RING_C-(RING_C-rFin)*e;
    kv.forEach((el,i)=>{el.textContent=fin[i].replace(/\d+(\.\d+)?/,m=>{const d=(m.split('.')[1]||'').length;return (parseFloat(m)*e).toFixed(d);});});
    if(t<1)requestAnimationFrame(step);else done();
  };
  requestAnimationFrame(step);
}
$('stRun').onclick=runStressAnim;

buildStress();
scheduleStress();


/* ===== Backup & restore ===== */
const BK_KEYS=['nw','fi','stressTest','theme','tab'];
let bkT=0;function bkMsg(t,bad){const m=$('bkMsg');m.textContent=t;m.style.color=bad?'var(--bad)':'var(--good)';clearTimeout(bkT);bkT=setTimeout(()=>m.textContent='',5000);}
$('bkDown').onclick=()=>{
  const data={};
  BK_KEYS.forEach(k=>{try{const v=localStorage.getItem(k);if(v!==null)data[k]=v;}catch(_){}});
  const blob=new Blob([JSON.stringify({app:'financial-planning',version:1,saved:new Date().toISOString(),data},null,2)],{type:'application/json'});
  const a=document.createElement('a');a.href=URL.createObjectURL(blob);
  a.download='financial-planning-backup-'+new Date().toISOString().slice(0,10)+'.json';
  document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),1000);
  bkMsg('Backup downloaded. Keep the file somewhere safe: it contains your financial details.');
};
$('bkUp').onclick=()=>$('bkFile').click();
$('bkFile').onchange=e=>{
  const f=e.target.files[0];e.target.value='';if(!f)return;
  const r=new FileReader();
  r.onerror=()=>bkMsg('Could not read that file.',true);
  r.onload=()=>{
    let j;try{j=JSON.parse(r.result);}catch(_){bkMsg('That is not a valid backup file.',true);return;}
    if(!j||j.app!=='financial-planning'||!j.data||typeof j.data!=='object'){bkMsg('That file is not a Financial Planning backup.',true);return;}
    const keys=BK_KEYS.filter(k=>typeof j.data[k]==='string');
    for(const k of keys){try{JSON.parse(j.data[k]);}catch(_){if(k!=='theme'&&k!=='tab'){bkMsg('The backup file is damaged ('+k+').',true);return;}}}
    if(!keys.length){bkMsg('The backup file has no data.',true);return;}
    if(!confirm('Restore this backup? It replaces the data currently in this browser.'))return;
    try{keys.forEach(k=>localStorage.setItem(k,j.data[k]));}catch(_){bkMsg('Could not save to this browser.',true);return;}
    location.reload();
  };
  r.readAsText(f);
};
try{if(navigator.storage&&navigator.storage.persist)navigator.storage.persist();}catch(_){}
