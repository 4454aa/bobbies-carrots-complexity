'use strict';
// Print the checked control data. Run from lean/: node generate-controllers.cjs ../demo/复现
const path=require('node:path'), root=process.argv[2]||'../demo/复现';
const L=require(path.resolve(root,'布局清单.js'));
for(const [i,[name,o]] of Object.entries(Object.entries(L))){
  const w=o.map[0].length,p=a=>a[1]*w+a[0];
  const arr=Object.entries(o.expected).filter(([k])=>k!=='end').map(([k,v])=>
    `  (${p(o.states[k])}, ${o.veto[k]==='D'}, [${[...'UDLR'].map(d=>v[d]?'some '+p(o.states[v[d]]):'none').join(', ')}])`);
  console.log(`def controller${i} : ControlCase := ⟨${JSON.stringify(o.map)}, [\n${arr.join(',\n')}\n]⟩ -- ${name}`);
}
console.log("theorem all_controller_contracts : " + Object.keys(L).map((_,i)=>`contract controller${i} = true`).join(" ∧\n  ") + " := by native_decide");
