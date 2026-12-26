const base=require('./base');
const {ROT,LEFT,SWAP,mapOf,values}=base;

// Nonempty descending runs reach the full-prefix threshold when it is at most one.
function fullPrefixAlways(n) {
  return Number.isSafeInteger(n)&&n>=2&&1>=n-1;
}

function order(n) {
  return [...Array.from({length:n},(_,j)=>j+1),n+2,0,n+1];
}
function level(BC,n) {
  return BC.parse({map:mapOf(n+1),movement:'serial',goal:'cover',order:order(n)});
}
function ranks(n) {
  return [...Array.from({length:n},(_,i)=>i),n+1];
}
function decode(level,state,n) {
  const data=ranks(n).map(i=>state.p[i]);
  const slots=values(level,{p:data},n+1);
  const sentinel=slots.indexOf(n);
  return slots.slice(sentinel+1).concat(slots.slice(0,sentinel)).map(rank=>n-rank);
}

const operations={r:ROT,l:LEFT,t:SWAP};
function operationProgram() {
  const tests={
    testPrevS:{before:'r',after:'l',less:true,sentinel:true},
    testNextS:{before:'l',after:'r',less:true,sentinel:true},
    testAsc:{before:'',after:'',less:false},
    // The preparation has already moved the farther candidate left once.
    testSkip:{before:'tr',after:'',greaterAfter:'lt',less:true},
  };
  const result={};
  for(const [name,[instruction,...next]] of Object.entries(base.program)) {
    if(tests[instruction]) {
      const {before,after,greaterAfter,less,sentinel}=tests[instruction];
      result[name]={sentinel,before,after,greaterAfter,less:next[less?0:1],greater:next[less?1:0]};
    } else {
      const emit={L:'r',R:'l',swap:'t',checkpoint:'',finish:''};
      result[name]={moves:instruction.split(' ').map(op=>emit[op]).join(''),next:next[0]};
    }
  }
  return result;
}

function emitTape(word) {
  const stack=[];
  for(const op of word) {
    const previous=stack.at(-1);
    if((op==='r'&&previous==='l')||(op==='l'&&previous==='r'))stack.pop();
    else stack.push(op);
  }
  return stack.map(op=>operations[op]).join('');
}

module.exports={...base,fullPrefixAlways,order,ranks,level,decode,operationProgram,emitTape};
