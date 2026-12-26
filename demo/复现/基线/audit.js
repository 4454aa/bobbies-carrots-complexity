const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const BC = require('./core');
const physical = require('./physical');
const model = require('./model');
const {arrange,dataCell,toBoard,boardDirection,orientTile,layoutFor} = require('./export');
const compileEdges = require('./compile');

const directions = 'UDLR';
const decision = model.operationProgram();

function requiredRabbits(board) {
  const required = new Set();
  for (const goal of board.goals) {
    const area = new Set([goal]);
    for (const cell of area) {
      const x = cell % board.width;
      for (const next of [
        x > 0 ? cell-1 : -1,
        x < board.width-1 ? cell+1 : -1,
        cell-board.width, cell+board.width,
      ]) {
        if (next >= 0 && next < board.grid.length && !'X#.'.includes(board.grid[next])) area.add(next);
      }
    }
    const residents = board.start.p.flatMap((position,rabbit) => area.has(position) ? [rabbit] : []);
    assert.equal(residents.length,1,'every exit is isolated with a single potential occupant');
    required.add(residents[0]);
  }
  const n=board.start.p.length-5;
  const ranks=[n+2,n,n+3,n+4];
  assert.deepEqual(required,new Set(ranks));
  return ranks;
}

function compareCore(raw, state, direction, sparseResult) {
  const board = physical(raw);
  const original = BC.parse(raw);
  const sameGrid = [...original.start.m].map((_,index) => board.tile(state,index));
  const coreState = {...original.start, p:[...state.p], m:sameGrid};
  const result = BC.step(original,coreState,direction);
  assert.equal(result.loop,sparseResult.loop);
  assert.deepEqual(result.s.p,sparseResult.s.p);
  for (let cell=0;cell<sameGrid.length;cell++) {
    assert.equal(result.s.m[cell],board.tile(sparseResult.s,cell));
  }
  assert.equal(BC.status(original,result.s),board.status(sparseResult.s));
}

function engineFixtures() {
  const tests = [
    [['@R...','@>v..','.^<..','.-|.o'],true],
    [['@X...','@>v..','.^<..','@...o'],true],
    [['@X...','@>v..','.^<..','...oo'],false],
    [['@-...','@R..o'],false],
    [['@..#o','@X..o','@....'],false,[2,0,1]],
  ];
  for (const [map,loops,order] of tests) {
    const raw={map,order,movement:'serial',goal:'cover'};
    const board=physical(raw);
    const result=board.step(board.start,'R');
    assert.equal(result.loop,loops);
    if (loops) assert.equal(result.s,board.start);
    compareCore(raw,board.start,'R',result);
  }
}

function replay(n, compareOriginal=false) {
  const layout=layoutFor(n);
  const exhaustiveCore=compareOriginal&&model.fullPrefixAlways(n);
  const {raw,main,checker,data:dataOrigin}=arrange(n);
  const board=physical(raw);
  const data=model.level(BC,n);
  let dataState = data.start;
  const required = requiredRabbits(board);
  const dead = s => required.some(rabbit => s.p[rabbit] < 0);
  const program = compileEdges(n);
  const checkpoints = model.abstract(n);
  let state = board.start;
  let q = 'init:0';
  let steps = 0, count = 0, fatal = 0, rollbacks = 0, comparisons = 0, longestWrong = 0;

  const position=(room,x,y)=>{
    const cell=toBoard(room,x,y);
    return cell.y*board.width+cell.x;
  };
  const button=position(dataOrigin,2,2);
  function checkPosition(q,state) {
    const [x,y]=layout.states[q];
    assert.equal(state.p[required[2]],position(main,x,y),'main position '+q);
    const [cx,cy]=model.checkerStates[q==='end'||layout.veto[q]==='D'?'up':'down'];
    assert.equal(state.p[required[3]],position(checker,cx,cy),'companion position '+q);
  }
  const projected=data.start.m.map((tile,pos)=>{
    if(tile==='#'||Math.floor(pos/data.w)===data.h-1)return -1;
    const {x,y}=dataCell(dataOrigin.sections,pos%data.w,Math.floor(pos/data.w));
    return y*board.width+x;
  });
  function checkData() {
    for (const [rabbit,pos] of dataState.p.entries()) {
      assert.equal(pos<0?pos:projected[pos],state.p[rabbit],'data rabbit '+rabbit);
    }
    for (const [pos,full] of projected.entries()) {
      if(full>=0)assert.equal(orientTile(dataState.m[pos]),board.tile(state,full));
    }
  }
  function rejects(branchState, dir, label) {
    const result = board.step(branchState,boardDirection[dir]);
    if(exhaustiveCore)compareCore(raw,branchState,boardDirection[dir],result);
    if (result.loop) {
      assert.equal(result.s,branchState,'global rollback must preserve the whole state');
      rollbacks++;
    } else {
      assert(dead(result.s),'illegal direction must lose an essential rabbit: '+label+' '+dir);
      fatal++;
    }
    assert.notEqual(board.status(result.s),'won');
  }
  function wrongBranch(branchState, direction, branch) {
    const script=direction===model.H[0]?model.H:decision[branch].sentinel?model.SENTINEL_V:model.V;
    let future=branchState, cursor=branch;
    let length=0;
    for (const [index,command] of [...script].entries()) {
      const choices=layout.expected[cursor];
      assert(choices[command],'wrong branch must still follow the compiled guard word');
      if (index>0) {
        assert.equal(Object.keys(choices).length,1,'wrong branch reached another decision early');
        for (const dir of directions) if (dir!==command) rejects(future,dir,cursor);
      }
      const result=board.step(future,boardDirection[command]);
      if(exhaustiveCore)compareCore(raw,future,boardDirection[command],result);
      assert(!result.loop,'a wrong comparison must not loop or escape');
      future=result.s;
      cursor=choices[command];
      length++;
      if (dead(future)) break;
      assert.equal(board.status(future),'playing');
      checkPosition(cursor,future);
    }
    assert(dead(future),'incorrect comparison did not kill an essential rabbit');
    assert.equal(future.p[required[decision[branch].sentinel?1:0]],-1,'incorrect comparison must kill the guard');
    comparisons++;
    longestWrong=Math.max(longestWrong,length);
  }

  let previous = model.decode(data,dataState,n);
  while (q!=='end') {
    assert.equal(board.status(state),'playing','premature win or loss');
    assert(!dead(state));
    checkPosition(q,state);
    const choices=layout.expected[q];
    const keys=Object.keys(choices);
    const chosen=keys.length===1 ? keys[0] : board.tile(state,button)==='R' ? model.H[0] : model.V[0];
    for (const dir of directions) {
      if (dir===chosen) continue;
      if (choices[dir]) wrongBranch(state,dir,q);
      else rejects(state,dir,q);
    }
    const result=board.step(state,boardDirection[chosen]);
    if (compareOriginal && (exhaustiveCore || steps<3 || choices[chosen]==='end' || q==='carryTest' && comparisons===1)) {
      compareCore(raw,state,boardDirection[chosen],result);
    }
    assert(!result.loop,'accepted move rolled back');
    assert(!dead(result.s));
    state=result.s;
    dataState=BC.step(data,dataState,chosen).s;
    checkData();
    steps++;
    if (q===program.checkpoint) {
      const value=model.decode(data,dataState,n);
      assert.deepEqual(value,checkpoints[count]);
      assert.deepEqual(value,model.cool(previous));
      previous=value;
      count++;
    }
    q=choices[chosen];
  }
  checkPosition(q,state);
  assert.equal(board.status(state),'won');
  assert.equal(count,checkpoints.length);
  assert.equal(count,Array.from({length:n},(_,i)=>i+1).reduce((a,b)=>a*b,1));
  const shortest=steps; // Only the listed route continues. Rollbacks can only add input.
  return {n,width:board.width,height:board.height,shortest,checkpoints:count,
    comparisons,longestWrong,fatal,rollbacks};
}

function verifyFamily() {
  // The fixed rooms and far end of the tape share the same coordinates for all n.
  const initial=arrange(3);
  for(const n of [2,3,4,5,6,7,8,9,10,11,16,32,64,128]) {
    const level=arrange(n);
    assert(level.raw.map.every(row=>row.length===26));
    if(model.fullPrefixAlways(n)) {
      assert(level.raw.map.length*level.raw.map[0].length<1000);
    } else {
      assert.equal(level.raw.map.length,Math.max(88,2*n+76));
      assert.deepEqual(level.main,initial.main);
      assert.deepEqual(level.checker,initial.checker);
      for(const i of [1,2]) {
        assert.deepEqual(toBoard(level.data.sections[i],0,0),toBoard(initial.data.sections[i],0,0));
      }
      assert.deepEqual(toBoard(level.data,level.data.width-1,0),toBoard(initial.data,initial.data.width-1,0));
    }
    const parsed=BC.parse(level.raw);
    assert.equal(parsed.start.p.length,n+5);
    assert.equal(parsed.g.length,4);
  }
}

if (require.main === module) {
  assert.deepEqual(compileEdges().edges,require('./edges.json'));
  assert.deepEqual(compileEdges(2).edges,require('./pair_edges.json'));
  engineFixtures();
  verifyFamily();
  const results=[];
  for (let n=2;n<=Number(process.argv[2]||5);n++) {
    const result=replay(n,n===2);
    console.log(result);
    results.push(result);
  }
  fs.writeFileSync(path.join(__dirname,'audit.json'),JSON.stringify(results,null,2)+'\n');
}
module.exports={engineFixtures,replay};
