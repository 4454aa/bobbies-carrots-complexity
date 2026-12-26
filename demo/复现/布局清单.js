
'use strict';
const base=require('./基线/V2装配.json');
const source={pair:require('./基线/V1-pair.json'),general:require('./基线/V1-general.json'),narrow:require('./基线/V1-narrow.json')};
const layouts=Object.fromEntries(Object.entries(base).map(([name,{k,...pack}])=>[name,{...source[k],pack}]));
const changes=[
 ['紧凑A','extendGeneral',require('./布局A.json'),24,0],
 ['紧凑B','extendNarrow',require('./布局B.json'),23,0],
];
for(const [name,old,layout,E,y] of changes)layouts[name]={...layout,pack:{...layouts[old].pack,E,y,v3:true}};
module.exports=layouts;
