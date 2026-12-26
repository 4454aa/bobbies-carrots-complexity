const ROT='RR', LEFT='LL', SWAP='RULURLDD', CMP='UD', SENTINEL_CMP='LDRRL', H='DDLR', V='RRLL', SENTINEL_V='RRLRLL';
const checkerMap=['##X#','v<@v','v>^v','v^o<','v#X^','>>>^'];
const checkerStates={up:[2,3],down:[2,1]};
const checkerMoves={up:{U:'down',D:null,L:'down',R:'up'},
  down:{U:null,D:'down',L:'up',R:'up'}};
const redTile=(width)=>2*width+2;

function rooms(slots,bit=0) {
  const width=2*slots+3;
  const last=2*slots;
  const rows=Array.from({length:10},()=>Array(width).fill('#'));
  const put=(x,y,c)=>{rows[y][x]=c;};

  // Odd cells are spacers. Each end wraps via a different one-way belt.
  for(let x=1;x<=last+1;x++)put(x,3,x%2?' ':'@');
  for(let x=0;x<last;x++)put(x,0,'>');
  for(let y=0;y<3;y++)put(last,y,'v');
  for(let y=1;y<=3;y++)put(0,y,'^');
  for(let y=3;y<6;y++)put(last+2,y,'v');
  for(let y=2;y<6;y++)if(y!==3)put(last+1,y,'v');
  for(let x=3;x<=last+2;x++)put(x,6,'<');
  for(let y=4;y<=6;y++)put(2,y,'^');

  for(const [i,c] of [...' >> '].entries())put(i+1,1,c);
  for(const [i,c] of [...(bit?' r<R':' R<r')].entries())put(i+1,2,c);

  // The reference guard presses the complementary button during this tap.
  put(1,4,bit?'R':'r');

  const gate=bit?'|':'-';
  const guard=['######','v<<<##','v>> ##','>o<@'+gate+'X',
    '###'+gate+'##','###X##','######','######','######','######'];
  const reference=bit?'r':'R';
  const sentinelGuard=['########','>'+reference+'>>>>>v','^>>v#v <',
    '^^#vv@'+gate+'X','^^ o<'+gate+'##',
    '^<<##X##','########','########','########','########'];
  return [rows.map(row=>row.join('')),guard,sentinelGuard];
}

function mapOf(slots,bit=0) {
  const parts=rooms(slots,bit);
  const map=parts[0].map((_,y)=>parts.map(room=>room[y]).join('#'));
  // Prevent the independent primitive simulation ending when both guards are home.
  map[9]='o'+map[9].slice(1);
  return map;
}

function run(BC,level,state,word) {
  for(const direction of word) {
    const result=BC.step(level,state,direction);
    if(result.loop)throw Error('unexpected belt loop');
    state=result.s;
  }
  return state;
}

function values(level,state,slots) {
  const result=Array(slots);
  for(const [rank,pos] of state.p.slice(0,slots).entries()) {
    const column=pos%level.w;
    const slot=column/2-1;
    if(Math.floor(pos/level.w)!==3 || !Number.isInteger(slot) ||
        slot<0 || slot>=slots || result[slot]!==undefined)throw Error('not at a tape checkpoint');
    result[slot]=rank;
  }
  return result;
}

// Program in terms of cursor. Logical values use reverse physical priority.
// Start at descending permutation (with the configured ranks); first perform a full prefix shift, then halt at its first return.
const program={
 start:['L','carryTest'], // cursor initially sentinel; choose last data record
 carryTest:['testPrevS','returnStart','carry'],
 carry:['L swap','carryTest'],
 returnStart:['checkpoint','scanNext'], // cursor is first data
 scanNext:['testNextS','halt','scanCmp'],
 scanCmp:['testAsc','chooseNext','scanAdvance'],
 scanAdvance:['R','scanNext'],
 chooseNext:['R','chooseEnd'], // cursor at i+1
 chooseEnd:['testNextS','carryTest','chooseCmp'],
 chooseCmp:['testSkip','chooseFar','carryTest'], // compare previous record's value and next record's value
 chooseFar:['R','carryTest'],
 halt:['finish','end']
};
function cool(a){let i=0;while(i+1<a.length&&a[i]>a[i+1])i++;let k=i>=a.length-2?a.length-1:a[i+2]>a[i]?i+1:i+2;return [a[k],...a.slice(0,k),...a.slice(k+1)];}
// Simpler abstract record simulation, independent from map, for checking program semantics.
function abstract(n){let a=[0,...Array.from({length:n},(_,i)=>n-i)],p=0,q='start',out=[],seen=new Set();for(let step=0;;step++){
 if(step>100*n*n*(out.length+1))throw Error('step cap');let [op,...next]=program[q];if(op==='checkpoint'){if(p!==1)throw Error('cursor');let key=a.slice(1).join(',');if(seen.has(key))throw Error('duplicate');seen.add(key);out.push(a.slice(1));}
 if(q==='halt'){if(p!==n)throw Error('halt cursor');return out;}
 let b;switch(op){case 'testPrevS':b=(p+n)%(n+1)===0;break;case 'testNextS':b=(p+1)%(n+1)===0;break;case 'testAsc':b=a[p]<a[p+1];break;case 'testSkip':b=a[p-1]>a[p+1];break;}
 if(b!==undefined){q=next[b?0:1];continue;}
 for(let x of op.split(' ')){if(x==='L')p=(p+n)%(n+1);else if(x==='R')p=(p+1)%(n+1);else if(x==='swap'){[a[p],a[(p+1)%(n+1)]]=[a[(p+1)%(n+1)],a[p]];}}
 q=next[0];
 }}
if(typeof module!=='undefined')module.exports={ROT,LEFT,SWAP,CMP,SENTINEL_CMP,H,V,SENTINEL_V,rooms,mapOf,checkerMap,checkerStates,checkerMoves,redTile,run,values,program,cool,abstract};
