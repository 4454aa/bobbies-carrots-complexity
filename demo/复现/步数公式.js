'use strict';
const graph=require('./基线/layout.json').expected;
const assert=require('node:assert/strict');
function edge(start,dir){
  let q=dir?graph[start][dir]:start, steps=dir?1:0;
  while(q!=='end'&&Object.keys(graph[q]).length===1){
    q=Object.values(graph[q])[0];
    if(++steps>100)throw Error('unexpected macro cycle');
  }
  return BigInt(steps);
}
const init=edge('init:0'),Cr=edge('carryTest','R'),Cd=edge('carryTest','D'),
  Nr=edge('scanNext','R'),Nd=edge('scanNext','D'),Sd=edge('scanCmp','D'),Sr=edge('scanCmp','R'),
  Er=edge('chooseEnd','R'),Ed=edge('chooseEnd','D'),Qd=edge('chooseCmp','D'),Qr=edge('chooseCmp','R');
function exact(n){
  if(!Number.isSafeInteger(n)||n<2)throw Error('n must be an integer >=2');
  if(n===2)return {checkpoints:2n,steps:36n};
  let fac=[1n];
  for(let i=1;i<=n;i++)fac.push(fac[i-1]*BigInt(i));
  const N=fac[n], M=BigInt(n-1);
  // Initial full-prefix relocation, and the scan of the final descending permutation.
  let steps=init+M*Cr+Cd+M*(Nr+Sd)+Nd;
  for(let m=1;m<n;m++){
    const exact=N/fac[m]-N/fac[m+1], k=BigInt(m);
    steps+=exact*(k*Nr+(k-1n)*Sd+Sr+k*Cr+Cd);
    if(m===n-1)steps+=exact*Ed;
    else {
      // Far cases: a[m+2] is smallest, a[m] next smallest; m choices for a[m+1].
      const far=N/fac[m+2]*k;
      steps+=exact*Er+far*Qd+(exact-far)*Qr;
    }
  }
  return {checkpoints:N,steps};
}
if(require.main===module){
  const prior=require('./基线/V2核验.json');
  for(const r of prior.rows)if(r.n<=10)assert.equal(exact(r.n).steps,BigInt(r.steps));
  for(const n of (process.argv.slice(2).map(Number).length?process.argv.slice(2).map(Number):[2,3,4,5,6,7,8,9,10,11,12,20])) {
    const r=exact(n);console.log(n,String(r.checkpoints),String(r.steps));
  }
}
module.exports=exact;
