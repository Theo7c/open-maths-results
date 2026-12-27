// As coarsen.js, for cells that the search accepted only on a mesh the Lean checker does not take (it needs N | 5760, so N <= 128 here):
// such a cell first tries larger m, then is cut in halves (same Q) until every piece is accepted by the unmodified verify(). usage: coarsen2.js IN OUT
const fs=require('fs'),{verify}=require('../../sharp-ends-work/twocap2.js'),{parse,f}=require('../../sharp-ends-work/exact.js');
const Ns=[4,8,16,32,64,128],ms=[2,3,4,5,6,8,10,12,16,20,24],opt=[];for(const N of Ns)for(const m of ms)opt.push([2*N*N*(m+6),N,m]);opt.sort((a,b)=>a[0]-b[0]);
let tot=0,cut=0;const hist={},out=[],arg=c=>[...[c.l0,c.l1,c.D0,c.D1].map(parse),c.i0,c.i1,c.Q];
const mid=(x,y)=>parse(x).add(parse(y)).div(f(2))+'';
function halves(c,k){if(k===2){if(c.i1-c.i0<2)return null;const h=(c.i0+c.i1)>>1;return[{...c,i1:h},{...c,i0:h}]}
 const[p,q]=k?['D0','D1']:['l0','l1'],h=mid(c[p],c[q]);return[{...c,[q]:h},{...c,[p]:h}]}
function go(c,dep){const top=verify(...arg(c),128,24);
 if(top>0)for(const[w,N,m]of opt){const v=verify(...arg(c),N,m);if(v>0){tot+=2*N*N*m;hist[N+','+m]=(hist[N+','+m]||0)+1;out.push({...c,N,m,margin:v,origN:c.N,origm:c.m});return}}
 if(top>-.002){const v=verify(...arg(c),128,40);if(v>0){tot+=2*128*128*40;hist['128,40']=(hist['128,40']||0)+1;out.push({...c,N:128,m:40,margin:v,origN:c.N,origm:c.m});return}}
 if(dep>8)throw Error('none');let best=null;
 for(const k of[0,1,2]){const h=halves(c,k);if(!h)continue;const v=Math.min(...h.map(x=>verify(...arg(x),64,16)));if(!best||v>best[0])best=[v,h]}
 cut++;for(const h of best[1])go(h,dep+1)}
for(const c of fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(JSON.parse)){if(c.kind==='accepted')go(c,0);else out.push(c)}
fs.writeFileSync(process.argv[3],out.map(x=>JSON.stringify(x)).join('\n')+'\n');console.log('cuts',cut,'shell steps',tot,JSON.stringify(hist));
