"""Compose game fixtures with the original pixel sprites. No network required."""
from pathlib import Path
import argparse,json,shutil,subprocess,zipfile
from PIL import Image,ImageDraw,ImageFont
here=Path(__file__).resolve().parent
assets=here/'assets';fig=here/'figures';data=here/'boards.json'
def snapshot(root):
    study=root/'研究'/'步数阶次研究'/'复现'
    js="const e=require('./导出');const m=require('./基线/model');const f=require('./步数公式'); const table={}; for(const n of [2,3,6,10,14,15]) {const r=e.full(n);table[n]={map:r.map,order:r.order,steps:String(f(n).steps)};} console.log(JSON.stringify({table,modules:[...m.rooms(4),e.checkerTiles]}));"
    result=subprocess.run(['node','-e',js],cwd=study,check=True,capture_output=True,encoding='utf-8')
    sets=json.loads(result.stdout)
    with zipfile.ZipFile(study/'历史归档.zip') as z:
        item='紧凑实验/周期轮_209步.json'
        sets['period']=json.loads(z.read(item).decode('utf-8'))
    sets['demo']={'a':['#######','#@>> o#','#######'],'b':['#######','# >>@o#','#######']}
    for f in ('tileset.png','BobbyCarrot.png'):
        shutil.copyfile(root/'源码'/'assets'/f,assets/f)
    data.write_text(json.dumps(sets,ensure_ascii=False,indent=2),encoding='utf-8')

def draw(rows,tile,rabbit,path,order=None,tint_wall=False,badge=True):
    w,h=len(rows[0]),len(rows)
    assert all(len(row)==w for row in rows)
    size=32
    idx={' ':18,'@':21,'o':44,'X':31,'R':22,'r':23,'<':40,'>':41,'^':42,'v':43,'-':28,'|':29,'#':0,'.':0}
    sprites={c:tile.crop((k%8*16,k//8*16,k%8*16+16,k//8*16+16)).resize((size,size),Image.Resampling.NEAREST) for c,k in idx.items()}
    if tint_wall:
        for c in '#.':
            sprites[c]=Image.blend(sprites[c],Image.new('RGBA',(size,size),'#172a23'),.74)
    pos=[(x,y) for y,row in enumerate(rows) for x,c in enumerate(row) if c=='@']
    ranks={pos[i]:k+1 for k,i in enumerate(order if order is not None else range(len(pos)))}
    out=Image.new('RGBA',((w+2)*size,(h+2)*size),'#172a23')
    for y in range(-1,h+1):
        for x in range(-1,w+1):
            c=rows[y][x] if 0<=x<w and 0<=y<h else '#'
            out.alpha_composite(sprites[c],((x+1)*size,(y+1)*size))
    rabbit=rabbit.resize((36,48),Image.Resampling.NEAREST)
    painter=ImageDraw.Draw(out)
    font=ImageFont.load_default(size=13)
    for x,y in pos:
        xx,yy=(x+1)*size,(y+1)*size
        out.alpha_composite(rabbit,(xx-2,yy-16))
        if badge:
            painter.ellipse((xx+15,yy+15,xx+32,yy+32), fill='#182c23',outline='#f2d28c',width=1)
            painter.text((xx+23.5,yy+23.5),str(ranks[x,y]),fill='#fff5db',anchor='mm',font=font)
    if not pos and len(rows)==1:
        out=out.crop((size,size,(w+1)*size,2*size))
    out.convert('RGB').save(path,optimize=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--from-project',type=Path)
    args=parser.parse_args()
    assets.mkdir(exist_ok=True);fig.mkdir(exist_ok=True)
    if args.from_project: snapshot(args.from_project.resolve())
    sets=json.loads(data.read_text(encoding='utf-8'))
    tile=Image.open(assets/'tileset.png').convert('RGBA')
    bunny=Image.open(assets/'BobbyCarrot.png').convert('RGBA')
    def save(rows,name,order=None,**kw):draw(rows,tile,bunny,fig/(name+'.png'),order,**kw)
    for n,name in (('2','pair'),('15','n15')):
        z=sets['table'][n]
        save(z['map'],name,z['order'],tint_wall=True,badge=(n=='2'))
    save(sets['period']['map'],'period',sets['period'].get('order'),tint_wall=True)
    for name,rows in sets['demo'].items():save(rows,'move-'+name,badge=False)
    for name,rows in zip(['tape','compare','sentinel','check'],sets['modules']):
        save(rows[:7],name,badge=False,tint_wall=True)
    for name,row in [('floor',' '),('goal','o'),('carry','>'),('spike','X'),('red','R'),('gate','|')]:
        save([row],name,badge=False)
    bunny.save(fig/'bobby.png')
if __name__=='__main__':main()
