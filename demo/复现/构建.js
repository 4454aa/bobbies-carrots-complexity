'use strict';
const fs=require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const read=f=>fs.readFileSync(path.join(__dirname,f),'utf8');
const layouts=require('./布局清单.js'),exact=require('./步数公式.js');
const audit=Array.from({length:19},(_,i)=>({n:i+2,shortest:String(exact(i+2).steps)}));
const compile=require('./基线/compile');
const layoutEntry=(l,n)=>{
  const names=Object.keys(l.states);
  const cp=compile(n).checkpoint;
  return {map:l.map,pack:l.pack,names,positions:names.map(k=>l.states[k]),
    inputs:names.map(k=>Object.keys(l.expected[k]??{}).join('')),
    checkpoint:names.indexOf(cp),checkpointNext:names.indexOf(Object.values(l.expected[cp])[0])};
};
const bundle=Object.fromEntries(Object.entries(layouts).map(([name,l])=>[name,layoutEntry(l,name==='pair2'?2:3)]));
bundle.audit=audit;
let html=read('./基线/原网页模板.txt');
function replace(needle,content){
  assert(html.includes(needle),'原演示结构已变更：'+needle);
  html=html.replace(needle,()=>content);
}
const a=html.indexOf('const bundle = '), b=html.indexOf('const base = ',a);
assert(a!==-1&&b>a);
html=html.slice(0,a)+'const bundle = '+JSON.stringify(bundle)+';\n'+html.slice(b);
const c=html.indexOf('const boardDirection='),d=html.indexOf('const $=id=>',c);
assert(c>0&&d>c);
const src=read('导出.js').split("if(typeof module!=='undefined')")[0];
html=html.slice(0,c)+src+'\n'+html.slice(d);
replace('controller=m.fullPrefixAlways(n)?bundle.pair:bundle.general;','controller=bundle[variantName(n,Object.fromEntries(Object.entries(bundle).filter(([,v])=>v.pack)))];');
replace('const layout={map:controller.map.map(row=>row.replace(/(\\d+)(\\D)/g,(_,count,tile)=>tile.repeat(+count)))};','const layout={map:controller.map,pack:controller.pack};');
replace('<h1>阶乘步数构造</h1>','<h1>阶乘步数构造 · 紧凑版</h1>');
replace('<option>8</option></select>',Array.from({length:13},(_,i)=>'<option>'+(i+8)+'</option>').join('')+'</select>');
replace('已核验最短指令','最短方向输入');

replace("preview('checker',{...game.checker,rows:m.checkerMap})","preview('checker',game.checkerRoom)");
replace("proof.shortest.toLocaleString()", "BigInt(proof.shortest).toLocaleString('en-US')");
replace('<button id="export">导出地图 JSON</button>',
 '<button id="export">导出地图 JSON</button></div><div class="tools"><label>总格数预算 <input type="number" id="budget" min="1" max="100000000" value="2288" style="width:7em"></label><output id="budgetOut" aria-live="polite"></output>');
const exactSource=read('步数公式.js');
const a2=exactSource.indexOf('function edge'),b2=exactSource.indexOf('if(require.main===module)');
assert(a2>0&&b2>a2);
const exactBody='const exactSteps=(function(){const graph='+JSON.stringify(require('./基线/layout.json').expected)+';\n'+exactSource.slice(a2,b2)+'\nreturn exact;})();';
const budget="\nconst V3=Object.fromEntries(Object.entries(bundle).filter(([,v])=>v.pack));\nconst V2=Object.fromEntries(Object.entries(V3).filter(([,v])=>!v.pack.v3));\nfunction versionMax(B,old){\n  const layouts=old?V2:V3;\n  let best=0;\n  for(let n=2;n<=30;n++){\n    const [w,h]=footprint(layouts[variantName(n,layouts)].pack,n);\n    if(w*h<=B)best=n;\n  }\n  for(const l of Object.values(layouts)){\n    const p=l.pack;\n    // For n>30 only the 24-wide tail proof is eligible under the comparison envelope.\n    if(p.n!==undefined||p.H!==24)continue;\n    const h=Math.floor(B/p.H),n=Math.floor((h-p.W+p.E-4)/2);\n    if(n>30&&h>=p.W)best=Math.max(best,n);\n  }\n  return best;\n}\nfunction displayBudget(){\n  const B=Number($('budget').value);\n  if(!Number.isSafeInteger(B)||B<1||B>100000000){$('budgetOut').textContent='请输入 1 至 100,000,000 格';return;}\n  const old=versionMax(B,true),n=versionMax(B,false);\n  const label=k=>k?'n='+k:'无可放入的样例';\n  const steps=n>0&&n<=80?'；新版最短 '+exactSteps(n).steps.toLocaleString('en-US')+' 步':'';\n  $('budgetOut').textContent='上一版 '+label(old)+' → 新版 '+label(n)+steps;\n}\n$('budget').addEventListener('input',displayBudget);\ndisplayBudget();\n";
replace("const $=id=>document.getElementById(id);","const $=id=>document.getElementById(id);\n"+exactBody+"\n"+budget);
fs.writeFileSync(path.join(__dirname,'../index.html'),html);

