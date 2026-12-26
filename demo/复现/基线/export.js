const boardDirection={U:'L',D:'R',L:'D',R:'U'};
const rotatedTile={'^':'<','v':'>','<':'v','>':'^','-':'|','|':'-'};

// Positions in the controller's original axes. All four fixed rooms keep their
// coordinates, and the right end of the lengthening tape stays at column 16.
const family={
  crossSize:26,
  fixedLength:88,
  tapeEnd:16,
  near:{x:81,y:9},
  sentinel:{x:80,y:3},
  checker:{x:81,y:15},
};

function orientTile(tile) {
  return rotatedTile[tile]??tile;
}

function toBoard(origin,x,y) {
  return {x:origin.x+y,y:origin.y-x};
}

const adjacent=[[0,0],[1,0],[-1,0],[0,1],[0,-1]];

function packRooms(main,rooms,crossSize) {
  const occupied=rows=>rows.flatMap((row,y)=>Array.from(row,(tile,x)=>tile==='#'?null:[x,y]).filter(Boolean));
  const mainTiles=occupied(main);
  const shapes=rooms.map(occupied);
  const end=main[0].length+rooms.reduce((size,rows)=>size+rows[0].length+1,0);
  for(let length=main[0].length;length<=end;length++) {
    const stride=length+2;
    const index=(x,y)=>(y+1)*stride+x+1;
    const halo=(tiles,x,y)=>new Set(tiles.flatMap(([cx,cy])=>
      adjacent.map(([dx,dy])=>index(cx+x+dx,cy+y+dy))));
    const wall=halo(mainTiles,0,0);
    const options=shapes.map((shape,i)=>{
      const xs=shape.map(([x])=>x),ys=shape.map(([,y])=>y);
      const minX=Math.min(...xs),maxX=Math.max(...xs);
      const minY=Math.min(...ys),maxY=Math.max(...ys);
      const locations=[];
      for(let y=-minY;y<crossSize-maxY;y++) {
        for(let x=-minX;x<length-maxX;x++) {
          const cells=shape.map(([cx,cy])=>index(x+cx,y+cy));
          if(cells.some(cell=>wall.has(cell)))continue;
          locations.push({x,y,cells,halo:halo(shape,x,y)});
        }
      }
      return {i,locations};
    }).sort((a,b)=>a.locations.length-b.locations.length);
    const origins=[];
    function place(depth,placed) {
      if(depth===options.length)return true;
      const {i,locations}=options[depth];
      for(const candidate of locations) {
        if(placed.some(other=>candidate.cells.some(cell=>other.halo.has(cell))))continue;
        origins[i]={x:candidate.x,y:candidate.y};
        if(place(depth+1,[...placed,candidate]))return true;
      }
      return false;
    }
    if(place(0,[]))return {length,origins};
  }
  throw Error('rooms do not fit the compact controller');
}

function arrangeBoard(n,model,layout) {
  if(!Number.isSafeInteger(n)||n<2)throw Error('n 必须为至少 2 的整数');
  const rooms=model.rooms(n+1);
  const width=family.crossSize;
  const tapeStart=family.tapeEnd+1-rooms[0][0].length;
  const pair=model.fullPrefixAlways(n);
  const packed=pair
    ?packRooms(layout.map,[...rooms,model.checkerMap],width)
    :{length:family.fixedLength,origins:[{x:tapeStart,y:0},family.near,family.sentinel,family.checker]};
  const orient=({x,y})=>({x:y,y:packed.length-1-x});
  const main=orient({x:0,y:0});
  const checker=orient(packed.origins[3]);
  const sections=rooms.map((rows,i)=>({...orient(packed.origins[i]),rows}));
  const height=packed.length+(pair?0:Math.max(0,-tapeStart));
  const cells=Array.from({length:height},()=>Array(width).fill('#'));
  const owners=Array.from({length:height},()=>Array(width).fill(null));

  function place(room,owner) {
    const starts=[];
    for(const [row,line] of room.rows.entries())for(const [column,tile] of [...line].entries()) {
      if(tile==='#')continue;
      const {x,y}=toBoard(room,column,row);
      if(x<0||y<0||x>=width||y>=height)throw Error('room outside the common board');
      for(const [dx,dy] of adjacent) {
        const neighbor=owners[y+dy]?.[x+dx];
        if(neighbor!==null&&neighbor!==undefined&&neighbor!==owner)throw Error('rooms must be isolated');
      }
      owners[y][x]=owner;
      cells[y][x]=orientTile(tile);
      if(tile==='@')starts.push(y*width+x);
    }
    return starts;
  }

  const dataStarts=sections.flatMap((room,index)=>place(room,index));
  const mainStarts=place({...main,rows:layout.map},3);
  const checkerStarts=place({...checker,rows:model.checkerMap},4);
  const scanOrder=new Map();
  for(const [y,row] of cells.entries())for(const [x,tile] of row.entries()) {
    if(tile==='@')scanOrder.set(y*width+x,scanOrder.size);
  }
  const order=[...model.order(n).map(i=>dataStarts[i]),...mainStarts,...checkerStarts]
    .map(pos=>scanOrder.get(pos));
  const map=cells.map(row=>row.join(''));
  let column=0;
  for(const section of sections) {
    section.column=column;
    section.width=section.rows[0].length;
    column+=section.width+1;
  }
  return {raw:{map,movement:'serial',goal:'cover',order},data:{...sections[0],sections},main,checker};
}

function dataCell(sections,column,row) {
  const section=sections.find(item=>item.column<=column && column<item.column+item.width);
  if(!section)throw Error('expected a tape or guard tile');
  return toBoard(section,column-section.column,row);
}

if(typeof module!=='undefined') {
  const fs=require('node:fs'),model=require('./model');
  const layoutFor=n=>model.fullPrefixAlways(n)?require('./pair_layout.json'):require('./layout.json');
  const arrange=n=>arrangeBoard(n,model,layoutFor(n));
  const full=n=>arrange(n).raw;
  if(require.main===module) {
    const n=Number(process.argv[2]??2);
    const level=full(n);
    require('./core').parse(level);
    fs.writeFileSync(process.argv[3]??'level-'+n+'.json',JSON.stringify(level));
  }
  module.exports={arrange,full,dataCell,toBoard,boardDirection,orientTile,layoutFor};
}

