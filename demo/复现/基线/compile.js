const fs=require('node:fs'), path=require('node:path');
const model=require('./model');

// The shortest descending prefix has one element. If it already reaches
// the full-prefix threshold, the Cool-lex prefix is constant.
function compilePair() {
  const restore='RLL';
  const prepare='LR';
  return {
    edges:[
      ['init','pairCycle','L'],
      ['pairCycle','scanCmp',restore+model.SWAP+prepare+model.CMP],
      ['scanCmpR','pairCycle',''],
      ['scanCmpD','end','DLR'],
    ],
    checkpoint:'pairCycle:'+(restore.length+model.SWAP.length-1),
  };
}

function compileEdges(n) {
  if(model.fullPrefixAlways(n))return compilePair();
  const program=model.operationProgram();
  const edges=[];
  let checkpoint;

  function connect(name,word,operations,next,fold) {
    for (;;) {
      const node=program[next];
      if(next==='returnStart') {
        word+=model.emitTape(operations);
        operations='';
        checkpoint=name+':'+(word.length-1);
      }
      if(node.less) {
        word+=model.emitTape(operations+node.before);
        if(fold && word.startsWith(fold[0]))word=fold[1]+word.slice(fold[0].length);
        // Both inspection words begin with the checker in its upper phase.
        const initial=name==='init'?'down':model.checkerMoves.down[name.at(-1)];
        const checker=[...word].reduce((state,d)=>model.checkerMoves[state]?.[d],initial);
        if(!checker)throw Error('invalid checker word '+name+': '+word);
        if(checker==='down')word+='LR';
        word+=node.sentinel?model.SENTINEL_CMP:model.CMP;
        break;
      }
      operations+=node.moves;
      next=node.next;
    }
    edges.push([name,next,word]);
  }

  connect('init','LR','','start');
  for(const [name,node] of Object.entries(program)) {
    if(!node.less)continue;
    for(const [word,next,restore] of [[model.H,node.less,node.after],
      [node.sentinel?model.SENTINEL_V:model.V,node.greater,node.greaterAfter??node.after]]) {
      if(next==='halt') {
        // The second D checks the answer. LR parks both guards.
        // Nothing reads the tape again.
        edges.push([name+word[0],'end','DLR']);
      } else {
        // Spend the guard's return directions on the first tape shift.
        let fold;
        if(word===model.H&&!node.sentinel)fold=['DLRLL','DLL'];
        if(word===model.V)fold=['RLLRR','RLR'];
        if(word===model.SENTINEL_V)fold=['RLRLLRR','RLR'];
        connect(name+word[0],word.slice(1),restore,next,fold);
      }
    }
  }
  return {edges,checkpoint};
}

if(require.main===module) {
  for(const [file,n] of [['edges.json',undefined],['pair_edges.json',2]]) {
    fs.writeFileSync(path.join(__dirname,file),JSON.stringify(compileEdges(n).edges)+'\n');
  }
}
module.exports=compileEdges;
