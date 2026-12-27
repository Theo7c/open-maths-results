// For each accepted cell of a saved file find the cheapest mesh (N,m) that the unmodified verify() still accepts. usage: coarsen.js IN OUT
const fs=require('fs'),{verify}=require('../../sharp-ends-work/twocap2.js'),{parse}=require('../../sharp-ends-work/exact.js');
const Ns=[4,8,16,32,64,128],ms=[2,3,4,5,6,8,10,12,16,20,24],opt=[];for(const N of Ns)for(const m of ms)opt.push([2*N*N*(m+6),N,m]);opt.sort((a,b)=>a[0]-b[0]);
let tot=0;const hist={},out=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(JSON.parse).map(c=>{if(c.kind!=='accepted')return c;
 const a=[c.l0,c.l1,c.D0,c.D1].map(parse);for(const[w,N,m]of opt){const v=verify(...a,c.i0,c.i1,c.Q,N,m);if(v>0){tot+=2*N*N*m;hist[N+','+m]=(hist[N+','+m]||0)+1;return{...c,N,m,margin:v,origN:c.N,origm:c.m}}}
 throw Error('none')});
fs.writeFileSync(process.argv[3],out.map(x=>JSON.stringify(x)).join('\n')+'\n');console.log('shell steps',tot,JSON.stringify(hist));
