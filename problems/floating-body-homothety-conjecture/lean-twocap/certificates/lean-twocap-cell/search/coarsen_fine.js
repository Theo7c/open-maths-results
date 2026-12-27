// As coarsen.js, with the meshes N = 256 and 512 as well (for TwoCapFine.lean, N | 23040), no cuts. For each N, smallest first, the largest
// m is tried first; if it fails, that N is skipped. usage: coarsen_fine.js IN OUT
const fs=require('fs'),{verify}=require('../../sharp-ends-work/twocap2.js'),{parse}=require('../../sharp-ends-work/exact.js');
const Ns=[16,32,64,128,256,512],ms=[4,5,6,8,10,12,16,20,24,28,32,40],hist={};let tot=0;
const best=c=>{const a=[c.l0,c.l1,c.D0,c.D1].map(parse),v=(N,m)=>verify(...a,c.i0,c.i1,c.Q,N,m);
 for(const N of Ns){if(!(v(N,40)>0))continue;for(const m of ms){const g=v(N,m);if(g>0)return[N,m,g]}}throw Error('none')};
const out=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(JSON.parse).map(c=>{if(c.kind!=='accepted')return c;
 const[N,m,g]=best(c);tot+=2*N*N*m;hist[N+','+m]=(hist[N+','+m]||0)+1;return{...c,N,m,margin:g,origN:c.N,origm:c.m}});
fs.writeFileSync(process.argv[3],out.map(x=>JSON.stringify(x)).join('\n')+'\n');console.log('shell steps',tot,JSON.stringify(hist));
