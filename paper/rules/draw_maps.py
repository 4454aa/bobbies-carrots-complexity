from pathlib import Path
from PIL import Image,ImageDraw,ImageFont
import sys
import json
p=Path(__file__).resolve().parent; root=p.parent; a=root/'源码/assets'; levels=json.loads((root/'源码/levels.json').read_text(encoding='utf-8'))
tiles=Image.open(a/'tileset.png').convert('RGBA'); rabbit=Image.open(a/'BobbyCarrot.png').convert('RGBA');
idx={' ':18,'*':19,'+':20,'o':44,'x':30,'X':31,'s':32,'S':33,'g':34,'G':35,'c':36,'C':37,'R':22,'r':23,'Y':38,'y':39,'⌜':24,'⌝':25,'⌟':26,'⌞':27,'-':28,'|':29,'<':40,'>':41,'^':42,'v':43,'e':45,'E':46,'@':21,'.':0,'#':0,'=':12}
font=ImageFont.load_default(size=15)
for i in ([int(arg) for arg in sys.argv[1:]] or [13, 16, 17, 18, 21, 22, 23, 25, 26, 27]):
 l=levels[i-1];m=l['map'];h=len(m);w=len(m[0]);im=Image.new('RGBA',((w+2)*32,(h+2)*32),'#36583c');
 def at(x,y):return m[y][x] if 0<=x<w and 0<=y<h else '.'
 for y in range(-1,h+1):
  for x in range(-1,w+1):
   c=at(x,y);k=idx[c]
   if c=='.':
    u,d,b,r=[at(x,y-1)=='.',at(x,y+1)=='.',at(x-1,y)=='.',at(x+1,y)=='.'];bits=8*u+4*d+2*b+r;k={15:0,14:1,13:2,11:3,7:4,10:5,9:6,5:7,6:8,0:0,3:10,12:11,4:4,8:9,1:6,2:5}.get(bits,0)
   t=tiles.crop((k%8*16,k//8*16,k%8*16+16,k//8*16+16)).resize((32,32),Image.Resampling.NEAREST);im.alpha_composite(t,((x+1)*32,(y+1)*32))
 positions=[(x,y) for y in range(h) for x in range(w) if m[y][x]=='@'];positions=[positions[j] for j in l.get('order',range(len(positions)))];
 for j,(x,y) in enumerate(positions,1):
  xx,yy=(x+1)*32,(y+1)*32;im.alpha_composite(rabbit.resize((36,48),Image.Resampling.NEAREST),(xx-2,yy-16));d=ImageDraw.Draw(im);d.ellipse((xx+16,yy+15,xx+32,yy+31),fill='#203227',outline='#d8c796');d.text((xx+24,yy+23),str(j),font=font,anchor='mm',fill='white')
 im.convert('RGB').save(p/'figures'/f'level{i:02d}.png')
