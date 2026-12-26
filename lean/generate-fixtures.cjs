'use strict';
const path=require('node:path'), fs=require('node:fs'), assert=require('node:assert/strict');
const root=process.argv[2]||'../demo/复现';
const load=f=>require(path.resolve(root,f));
const model=load('基线/model.js'), current=load('导出.js'), physical=load('基线/physical.js'), exact=load('步数公式.js');
const nmax=Number(process.argv[3]||6);
const json=JSON.stringify;
function fixture(n){
  const {raw,data}=current.arrange(n),layout=current.layoutFor(n);
  const b=physical(raw);
  const button=current.toBoard(data,2,2), buttonIndex=button.y*b.width+button.x;
  let state=b.start,q='init:0',word='';
  while(q!=='end'){
    const choices=layout.expected[q],keys=Object.keys(choices);
    const d=keys.length===1?keys[0]:b.tile(state,buttonIndex)==='R'?model.H[0]:model.V[0];
    const a=current.boardDirection[d]; const result=b.step(state,a);
    assert(!result.loop);
    state=result.s; word+=a; q=choices[d];
  }
  assert.equal(b.status(state),'won'); assert.equal(BigInt(word.length),exact(n).steps);
  const {width:w,grid:g,goals}=b;
  const regs=goals.map(goal=>{
    const room=new Set([goal]),edge=new Set;
    for(const p of room){
      for(const u of [p%w>0?p-1:-1,p%w+1<w?p+1:-1,p-w,p+w]){
        if(u<0||u>=g.length)continue;
        if('#.'.includes(g[u]))edge.add(u);else room.add(u);
      }
    }
    const rabbits=b.start.p.flatMap((p,i)=>room.has(p)?[i]:[]);
    assert.equal(rabbits.length,1);
    const mask=Array.from({length:g.length},(_,i)=>room.has(i)||edge.has(i)?'1':'0').join('');
    return `⟨${rabbits[0]},${goal}, mask ${json(mask)}⟩`;
  });
  return `def case${n} : Fixture := ⟨
  Board.ofRows ${json(raw.map)},
  ${json(raw.order)}, [${regs.join(',\n  ')}],
  ${json(word)}, ${word.length}⟩

theorem certified${n} : (case${n}.check = true) := by native_decide
theorem shortest${n} : case${n}.Claim := fixture_sound certified${n}
`;
}
for(let n=2;n<=nmax;n++)console.log(fixture(n));
