// two-cap J(Q) relative: 1 - LHS/RHS ; modes 0 old, 1 new
function J(l,D,al,Q,mode,N=32,m=16){const ca=Math.cos(al),sa=Math.sin(al),[A,B,C]=Q,K0=-(A+B)/3;const s=Math.sqrt(D*D-1);let tot=0;
 for(let i=0;i<N;i++){const z=(i+.5)/N,q=Math.sqrt(1-z*z);const rm=Math.min(D,1/z);
  for(let j=0;j<2*N;j++){const f=(j+.5)*Math.PI/(2*N),x=q*Math.cos(f);const c=Math.abs(ca*z+sa*x),q2=K0+A*x*x+B*z*z+C*x*z;
   const rc=(mode&&c>1/D)?D/(c+Math.sqrt(Math.max(0,1-c*c))*s):1;
   // exact radial integration: F(p)=int_1^p r^2 g
   const F=p=>.5*Math.max(0,p**3-Math.max(1,l*D/c)**3)/3-.5*Math.max(0,p**3-Math.max(1,l/z)**3)/3+q2*(p**5-1)/5;
   let best=-1e9;
   if(mode){for(let k=0;k<=m;k++)best=Math.max(best,F(rc+(rm-rc)*k/m));if(rm<=rc)best=F(rm)}
   else{best=0;let pr=0;for(let k=1;k<=m;k++){const v=F(1+(rm-1)*k/m);best+=Math.max(0,v-pr);pr=v}}
   tot+=best}}
 const lhs=4*tot*(1/N)*(Math.PI/(2*N));const Fb=b=>b-b**3/3;const rhs=Math.PI*(Fb(Math.min(1,l*D))-Fb(l));return 1-lhs/rhs}
function nm(f,x0,h,it){let S=[x0,...x0.map((_,i)=>x0.map((v,j)=>v+(i==j?h:0)))].map(x=>[f(x),x]);const n=x0.length;
 for(let t=0;t<it;t++){S.sort((a,b)=>b[0]-a[0]);const w=S[n],c=x0.map((_,j)=>S.slice(0,n).reduce((s,p)=>s+p[1][j],0)/n);const at=k=>{const x=c.map((v,j)=>v+k*(v-w[1][j]));return[f(x),x]};
  const r=at(1);if(r[0]>S[0][0]){const e=at(2);S[n]=e[0]>r[0]?e:r}else if(r[0]>S[n-1][0])S[n]=r;else{const k=at(-.5);if(k[0]>w[0])S[n]=k;else S=S.map((p,i)=>i?(x=>[f(x),x])(p[1].map((v,j)=>(v+S[0][1][j])/2)):p)}}
 S.sort((a,b)=>b[0]-a[0]);return S[0]}
function opt(l,D,al,mode,N=24,m=12){let b=[-9];for(const s of[[0,0,0],[-.5,.5,0]]){const r=nm(x=>J(l,D,al,x,mode,N,m),s,.3,90);if(r[0]>b[0])b=r}return b}
module.exports={J,opt,nm};
if(require.main===module)for(const l of[.44,.722,.74,.75,.76,.78,.8]){for(const D of[1.05,1.15,1.2,1.3,1.5,1.8]){const amin=Math.acos(1/D);const o=[];for(let k=0;k<=8;k++){const al=amin+(Math.PI/2-amin)*k/8;o.push(opt(l,D,al,0)[0].toFixed(2)+'/'+opt(l,D,al,1)[0].toFixed(2))}console.log(l,D,o.join(' '))}}
