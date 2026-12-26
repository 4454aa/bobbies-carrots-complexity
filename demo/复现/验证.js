'use strict';
const assert=require('node:assert/strict'), fs=require('node:fs'), path=require('node:path');
const engine=require('./基线/core.js'), model=require('./基线/model');
const current=require('./导出.js');
const layouts=require('./布局清单.js'), exact=require('./步数公式.js');
const oldCheck=require('./基线/V2核验.json');
const oldLayouts=Object.fromEntries(Object.entries(layouts).filter(([,d])=>!d.pack.v3));
const previous=n=>current.arrangeBoard(n,model,oldLayouts[current.variantName(n,oldLayouts)]).raw;
assert.equal(require('node:crypto').createHash('sha256').update(fs.readFileSync(require.resolve('./基线/core.js'))).digest('hex'),'46d1c5dafe0203a460c7d04dc22fa2d4584e0bfc34282623a2a4b5a40343954c');
function tiles(map,x=0,y=0){
  return map.flatMap((row,v)=>Array.from(row,(c,u)=>c==='#'?null:[(x+u)+','+(y+v),x+u,y+v]).filter(Boolean));
}
const sides=[[0,0],[1,0],[-1,0],[0,1],[0,-1]];
function tape(p,n){
  const w=2*n+5;
  return tiles(model.rooms(n+1)[0],p.E+1-w,p.y).filter(([_,x])=>x>=-1);
}
function tails(){
  for(const [name,l] of Object.entries(layouts)){
    const p=l.pack;
    if(p.tape)continue;
    let fixed=tiles(l.map,...p.main);
    const rooms=[...model.rooms(4).slice(1),current.checkerTiles];
    for(let i=0;i<rooms.length;i++)fixed.push(...tiles(rooms[i],...p.origins[i]));
    const blocked=new Set(fixed.flatMap(([_,x,y])=>sides.map(([a,b])=>(x+a)+','+(y+b))));
    const limit=Math.floor((p.E+7)/2)+3;
    for(let n=3;n<=limit;n++){
      const ts=tape(p,n);
      for(const [k] of ts)assert(!blocked.has(k),'tape collides: '+name+' '+k+' n='+n);
    }
    const project=n=>tape(p,n).map(c=>c[0]).sort();
    assert.deepEqual(project(limit),project(limit+1));
    console.log('uniform tape',name,p.H,p.W,p.E,'stable projection after n='+limit);
  }
}
function local(){
  const dirs='UDLR';
  const map=[...current.checkerTiles,'###','@#o'];
  const level=engine.parse({map,movement:'serial',goal:'cover'});
  for(const [name,[x,y]] of Object.entries(current.checkerStops)){
    for(const d of dirs){
      const s={...level.start,p:[3*y+x,level.start.p[1]]};
      const got=engine.step(level,s,d);
      assert(!got.loop);
      const next=model.checkerMoves[name][d];
      const dst=next?current.checkerStops[next]:null;
      assert.equal(got.s.p[0],dst?3*dst[1]+dst[0]:-1);
    }
  }
  const base=require('./基线/V1-general.json');
  for(const [key,l] of Object.entries(layouts)){
    if(!l.pack.v3)continue;
    for(const k of ['expected','veto'])assert.deepEqual(l[k],base[k]);
    const w=l.map[0].length;
    const m=[...l.map,'#'.repeat(w),'@#o'+'#'.repeat(w-3)];
    const board=engine.parse({map:m,movement:'serial',goal:'cover'});
    for(const [name,rs] of Object.entries(l.expected)){
      for(const direction of dirs){
        if(direction===l.veto[name]&&!rs[direction])continue;
        const [x,y]=l.states[name], start={...board.start,p:[y*w+x,board.start.p[1]]};
        const actual=engine.step(board,start,direction);
        assert(!actual.loop,name+direction);
        const dest=rs[direction]&&l.states[rs[direction]];
        assert.equal(actual.s.p[0],dest?dest[1]*w+dest[0]:-1,key+':'+name+direction);
      }
    }
    console.log('control graph',key,Object.keys(l.expected).length,'PASS');
  }
}
if(require.main===module){
  local();tails();
  const rows=[];
  for(const n of [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,20,24,25,26,48,128,1024]){
    const a=current.full(n),b=previous(n),w=a.map[0].length,h=a.map.length;
    const z=engine.parse(a);assert.equal(z.g.length,4);assert.equal(z.start.p.length,n+5);
    assert(w<=b.map[0].length&&h<=b.map.length&&w*h<=b.map[0].length*b.map.length);
    const f=exact(n);
    rows.push({n,width:w,height:h,area:w*h,old:[b.map[0].length,b.map.length],steps:String(f.steps),cycle:String(f.checkpoints),layout:current.variantName(n,layouts)});
  }
  for(const r of oldCheck.rows)assert.equal(exact(r.n).steps,BigInt(r.steps));
  const runner=require.resolve('./基线/export'),base=require('./基线/export');
  require.cache[runner].exports={...base,...current};
  const replay=require('./基线/audit').replay;
  const verified=[];
  for(const n of [2,3,4,5,6,...(process.argv.includes('--full')?[7]:[])]){
    const r=replay(n,true);assert.equal(BigInt(r.shortest),exact(n).steps);
    const ref=require('./基线/audit.json').find(x=>x.n===n);
    for(const k of ['checkpoints','comparisons','longestWrong','fatal','rollbacks'])assert.equal(r[k],ref[k]);
    verified.push(r);console.log('audit',n,r.width,r.height,r.shortest);
  }
  for(const r of rows.filter(x=>x.n<=16))console.log('size',r.n,r.width,r.height,r.steps);
  if(process.argv.includes('--write'))fs.writeFileSync(path.join(__dirname,'核验.json'),JSON.stringify({rows,verified},null,2)+'\n');
}
