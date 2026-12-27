// COPY of ../../sharp-ends-work/cover2.js that also saves every accepted cell (with Q, N, m) and every empty cell. usage: cover2_save.js l0 l1 Dlo LIMIT OUTFILE
const{f,ONE,parse,S}=require('../../sharp-ends-work/exact.js'),{verify,CA,NA}=require('../../sharp-ends-work/twocap2.js'),{nm,J}=require('../../sharp-ends-work/propose_q.js');
const T0=Date.now(),[,,a,b,dl,lim]=process.argv,LIM=+lim*1000,memo={};let acc=0,least=9,calls=0,skip=0;
function prop(l,D,al,fine){const g=[1.05,1.07,1.09,1.12,1.15,1.19,1.24,1.3,1.38,1.48,1.6,1.75],d=fine?Math.round(D*100)/100:g.reduce((x,y)=>Math.abs(y-D)<Math.abs(x-D)?y:x),L=fine?Math.round(l*200)/200:Math.round(l*50)/50;
 let A=fine?Math.round(al):Math.round(al/4)*4;A=Math.max(Math.ceil(Math.acos(1/d)*180/Math.PI)-1,A);const k=(fine?'f':'')+L.toFixed(3)+d+'_'+A;if(memo[k])return memo[k];
 let best=[-99];for(const s of fine?[prop(l,D,al,0).map(v=>v/S)]:[[0,0,0],[-.5,.5,0]]){const r=nm(x=>J(L,d,A*Math.PI/180,x,1,20,8),s,fine?.1:.3,fine?35:80);if(r[0]>best[0])best=r}
 const c=best[1].map(v=>Math.max(-3,Math.min(3,v)));return memo[k]=[3*Math.round(c[0]*S/3),3*Math.round(c[1]*S/3),Math.round(c[2]*S)]}
const bad=[],saved=[],rec=(kind,l0,l1,D0,D1,i0,i1,o)=>saved.push(JSON.stringify({kind,l0:l0+'',l1:l1+'',D0:D0+'',D1:D1+'',i0,i1,...o}));
function cover(l0,l1,D0,D1,i0,i1,dep){if(f(CA[i1][0],S).mul(D0).cmp(ONE)>0){skip++;rec('empty',l0,l1,D0,D1,i0,i1,{});return}
 const l=(l0.num()+l1.num())/2,D=(D0.num()+D1.num())/2,sh=[(l1.num()-l0.num())*1.5,(D1.num()-D0.num())*.6,(i1-i0)/NA*1.57];let v=-9;
 const mx=Math.max(...sh),small=mx<.015,mid=mx<.05;
 for(const fine of small?[1]:[0]){const q=prop(l,D,(i0+i1)/2/NA*90,fine);
  for(const[N,m,brk]of[[64,12,small?-.6:mid?-.25:-.09],[128,16,small?-.3:mid?-.1:-.05],[256,24,small?-.12:-.04],[512,32,0]]){v=verify(l0,l1,D0,D1,i0,i1,q,N,m);calls++;if(v>0){acc++;least=Math.min(least,v);rec('accepted',l0,l1,D0,D1,i0,i1,{Q:q,N,m,margin:v});return}if(v<brk||(N===256&&!small))break}}
 if(dep>=24||Date.now()-T0>LIM){bad.push([l0+'',l1+'',D0.num(),D1.num(),i0*90/NA,i1*90/NA,v]);return}
 let k=sh.indexOf(Math.max(...sh));if(k===2&&i1-i0<2)k=sh[0]>sh[1]?0:1;
 const h=(x,y)=>x.add(y).div(f(2));if(k===0){const c=h(l0,l1);cover(l0,c,D0,D1,i0,i1,dep+1);cover(c,l1,D0,D1,i0,i1,dep+1)}
 else if(k===1){const c=h(D0,D1);cover(l0,l1,D0,c,i0,i1,dep+1);cover(l0,l1,c,D1,i0,i1,dep+1)}else{const c=(i0+i1)>>1;cover(l0,l1,D0,D1,i0,c,dep+1);cover(l0,l1,D0,D1,c,i1,dep+1)}}
const DM=f(1826,1000);if(f(+a,1000).cmp(f(+b,1000))>=0)throw Error('args');let D=parse(dl);while(D.cmp(DM)<0&&bad.length<20){let n=ONE.add(D.sub(ONE).mul(f(5,4)));if(n.cmp(DM)>0)n=DM;for(let i=0;i<NA&&bad.length<20;i+=80)cover(f(+a,1000),f(+b,1000),D,n,i,i+80,0);if(process.env.V)console.error(n.num(),acc,Date.now()-T0);D=n}
console.log(bad.length?'NOT COVERED':'COVERED',`lam ${a} ${b} /1000 D ${dl} 913/500 accepted ${acc} empty ${skip} calls ${calls} least ${least.toExponential(2)} time ${Math.round((Date.now()-T0)/1000)}s`,JSON.stringify(bad.slice(0,2)));
require('fs').writeFileSync(process.argv[6],saved.join('\n')+'\n');
