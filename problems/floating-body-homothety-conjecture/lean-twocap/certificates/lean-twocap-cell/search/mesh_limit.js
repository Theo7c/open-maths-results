// NUMERICAL look at .390-.400: saved cells that needed N > 128, tried almost as a point (width 1e-5) with the same Q at N = 128, m = 32. usage: mesh_limit.js
const fs=require('fs'),W=__dirname+'/..';const{verify}=require(W+'/../sharp-ends-work/twocap2.js'),{parse}=require(W+'/../sharp-ends-work/exact.js');
const T=Date.now();for(const n of['396_400','392_396','390_392']){const cs=fs.readFileSync(W+'/search/cells_'+n+'.jsonl','utf8').trim().split('\n').map(JSON.parse).filter(c=>c.kind==='accepted'&&c.N>128);
let bad=[];for(const c of cs){if(Date.now()-T>50000){bad.push('time');break}
 const l=parse(c.l0),D=parse(c.D0),j=(c.i0+c.i1)>>1;const eps=parse('1/100000');
 const v=verify(l,l.add(eps),D,D.add(eps),j,j+1,c.Q,128,32);if(v<=.002)bad.push([+v.toFixed(5),c.D0,c.i0,c.i1,c.N,c.m,+c.margin.toFixed(5)])}
console.log(n,'cells needing N>128:',cs.length,'near-point margin at N=128,m=32 <=.002:',bad.length,JSON.stringify(bad))}
