'use strict';
const boardDirection={U:'L',D:'R',L:'D',R:'U'};
const rotatedTile={'^':'<','v':'>','<':'v','>':'^','-':'|','|':'-'};
const adjacent=[[0,0],[1,0],[-1,0],[0,1],[0,-1]];
const orientTile=c=>rotatedTile[c]??c;
const toBoard=(origin,x,y)=>({x:origin.x+y,y:origin.y-x});
const occupied=rows=>rows.flatMap((row,y)=>Array.from(row,(c,x)=>c==='#'?null:[x,y,c]).filter(Boolean));
const checkerTiles=['>>v','^Xv','^@v','>^v','^o<','^X^'];
const checkerStops={up:[1,4],down:[1,2]};
const footprint=(cfg,n)=>[cfg.H,cfg.W+(cfg.tape?0:Math.max(0,2*n+4-cfg.E))];
function variantName(n,variants){
  if(!Number.isSafeInteger(n)||n<2)throw Error('n 必须是 ≥2 的整数');
  if(n===2)return 'pair2';
  const prev=n<=5||n>=25?[24,Math.max(84,2*n+75)]:[25,Math.max(82,2*n+70)];
  const usable=(name,limit)=>{
    const p=variants[name].pack;
    const [w,h]=footprint(p,n);
    return (p.n===undefined||p.n===n)&&w<=limit[0]&&h<=limit[1];
  };
  const cmp=(a,b)=>{
    const [x,y]=footprint(variants[a].pack,n),[u,v]=footprint(variants[b].pack,n);
    return x*y-u*v||x-u||y-v||a.localeCompare(b);
  };
  const names=Object.keys(variants);
  const old=names.filter(name=>!variants[name].pack.v3&&usable(name,prev)).sort(cmp)[0];
  if(!old)throw Error('上版装配缺失');
  return names.filter(name=>usable(name,footprint(variants[old].pack,n))).sort(cmp)[0];
}
function arrangeBoard(n,model,layout) {
  if(!Number.isSafeInteger(n)||n<2)throw Error('n 必须是 ≥2 的整数');
  const cfg=layout.pack;
  if(!cfg)throw Error('缺少装配参数');
  const {W,H,E,y,origins,tape}=cfg;
  const rooms=model.rooms(n+1);
  const tapeStart=tape?tape[0]:E+1-rooms[0][0].length;
  const tapeY=tape?tape[1]:y;
  const length=W+Math.max(0,-tapeStart);
  const cells=Array.from({length},()=>Array(H).fill('#'));
  const owners=Array.from({length},()=>Array(H).fill(-1));
  const orient=([x,y])=>({x:y,y:W-1-x});
  const main=orient(cfg.main), checkerPhysical=orient(origins[2]);
  // Prior audit labels still use old checker coordinates [2,1] and [2,3].
  const checker={x:checkerPhysical.x+1,y:checkerPhysical.y+1};
  const sections=rooms.map((rows,i)=>({...orient(i===0?[tapeStart,tapeY]:origins[i-1]),rows}));
  let offset=0;
  for(const s of sections){s.width=s.rows[0].length;s.column=offset;offset+=s.width+1;}
  function place(room,owner){
    const starts=[];
    for(const [a,b,c] of occupied(room.rows)){
      const {x,y}=toBoard(room,a,b);
      if(x<0||x>=H||y<0||y>=length)throw Error('地图外的地块');
      for(const [dx,dy] of adjacent) {
        const p=owners[y+dy]?.[x+dx];
        if(p>=0&&p!==owner)throw Error('房间占位重叠或相邻');
      }
      owners[y][x]=owner;cells[y][x]=orientTile(c);
      if(c==='@')starts.push(y*H+x);
    }
    return starts;
  }
  const ds=sections.flatMap((room,i)=>place(room,i));
  const primary=place({...main,rows:layout.map},3), secondary=place({...checkerPhysical,rows:checkerTiles},4);
  const map=cells.map(row=>row.join(''));
  const rank=new Map(occupied(map).filter(([, ,tile])=>tile==='@').map(([x,y],i)=>[y*H+x,i]));
  const order=[...model.order(n).map(i=>ds[i]),...primary,...secondary].map(p=>rank.get(p));
  if(order.some(x=>x===undefined)||new Set(order).size!==order.length)throw Error('行动优先级异常');
  return {raw:{name:'步数研究 n='+n,map,order,movement:'serial',goal:'cover'},main,checker,checkerRoom:{...checkerPhysical,rows:checkerTiles},data:{...sections[0],sections}};
}
function dataCell(sections,column,row){
  const sec=sections.find(s=>column>=s.column&&column<s.column+s.width);
  if(!sec)throw Error('数据带越界');
  return toBoard(sec,column-sec.column,row);
}
if(typeof module!=='undefined'){
  const fs=require('node:fs');
  const model=require('./基线/model');
  const variants=require('./布局清单.js');
  const layoutFor=n=>variants[variantName(n,variants)];
  const arrange=n=>arrangeBoard(n,model,layoutFor(n));
  const full=n=>arrange(n).raw;
  module.exports={arrangeBoard,arrange,full,layoutFor,variantName,dataCell,boardDirection,orientTile,toBoard,checkerTiles,checkerStops,footprint};
  if(require.main===module){
    const n=Number(process.argv[2]??3), s=JSON.stringify(full(n),null,2)+'\n';
    if(process.argv[3])fs.writeFileSync(process.argv[3],s,{flag:'wx'});else process.stdout.write(s);
  }
}
