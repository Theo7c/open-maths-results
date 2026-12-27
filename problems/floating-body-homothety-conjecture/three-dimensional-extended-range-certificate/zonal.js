// Zonal test (Z) with weights from any source: exact verifier, written independently of the published verify_zonal.py.
const X=require('./exact.js');const{f,F,ONE,ZERO,max,min,S,edges,cosB}=X;
const NP=2048,COS=[];for(let k=0;k<=NP;k++)COS.push(Math.min(k?COS[k-1]:S,cosB(f(k,NP))[1]));
// IDX[c+S] = least k with COS[k] <= c, for integer c in [-S,S]  => arccos(c/S) <= pi k/NP ; NP if none
const IDX=new Int16Array(2*S+1);{let k=NP;for(let c=-S;c<=S;c++){while(k>0&&COS[k-1]<=c)k--;IDX[c+S]=k}}
const FIX=1n<<80n;
const ceil80=q=>new F(q.n*FIX,q.d).ceil(),floor80=q=>new F(q.n*FIX,q.d).floor();
function counts(s,NZ,M,E,G){ // sum over signs of upper arccos counts; s integer <= S*lambda/r
 const out=new Int16Array(NZ*M);for(let i=0;i<NZ;i++){const z0=E.z[i],z1=E.z[i+1],ql=E.lo[i+1],qh=E.hi[i];for(let j=0;j<M;j++){
  const lo=ql*G.lo[j+1],hi=qh*G.hi[j];let t=0;for(let e=0;e<2;e++){const n=s*S-(e?-z0*G.z[j]:z1*G.z[j+1]);let c;
   if(n>=0)c=Math.floor(n/hi*S)-1;else c=lo>0?Math.floor(n/lo*S)-1:-S;
   if(c>S)c=S;if(c<-S)c=-S;t+=IDX[c+S]}out[i*M+j]=t}}return out}
function rows(l0,l1,R,NZ,M){const E=edges(NZ),G=edges(M),o=[];for(let l=0;l+1<R.length;l++){const r0=R[l],r1=R[l+1];
  const C=counts(X.dn(l0.div(r1)),NZ,M,E,G),tq=r1.mul(r1).div(f(2*NP*M)),A=[],H=[];
  for(let i=0;i<NZ;i++){const z=f(i+1,NZ),P2=f(3).mul(z).mul(z).sub(ONE).div(f(2)),r=P2.cmp(ZERO)>0?r1:r0;A.push(P2.mul(r).mul(r).mul(r).mul(r));
   H.push(r0.mul(f(i,NZ)).cmp(l1)>=0?r0.mul(r0).div(f(2)):ZERO)}
  const g=q=>q.mul(ONE.sub(q.mul(q).mul(r1).mul(r1)));o.push({C,tq,A,H,B:max(ZERO,min(g(l0),g(l1))).div(f(4))})}return o}
// d={l0,l1,D,R:[..],NZ,M,om:[ints],a:int}; returns least margin (Fraction)
function verify(d,pre){const l0=X.parse(d.l0),l1=X.parse(d.l1),D=X.parse(d.D),R=d.R.map(X.parse),{NZ,M,om,a}=d,K=om.length;
 const ok=c=>{if(!c)throw Error('bad certificate')};ok(l0.cmp(ZERO)>0&&l1.cmp(l0)>=0&&l1.cmp(ONE)<0&&R[0].cmp(ONE)===0&&R[R.length-1].cmp(D)>=0&&D.cmp(ONE)>0);
 for(let i=1;i<R.length;i++)ok(R[i].cmp(R[i-1])>0);ok(NZ%K===0&&M%K===0&&M<=1024&&Number.isInteger(a)&&a>=0&&om.every(v=>Number.isInteger(v)&&v>=0&&v<2**26));
 const mean=f(om.reduce((x,y)=>x+y,0),K);ok(mean.cmp(ZERO)>0);const cum=new Array(NZ).fill(0n);let worst=null;
 (pre||rows(l0,l1,R,NZ,M)).forEach((w,l)=>{const len=R[l+1].sub(R[l]);for(let i=0;i<NZ;i++){let T=0;for(let j=0;j<M;j++)T+=w.C[i*M+j]*om[Math.floor(j*K/M)]; // < 2^12*2^10*2^26
   const v=f(T).mul(w.tq).add(f(a).mul(w.A[i])).sub(f(om[Math.floor(i*K/NZ)]).mul(w.B)).div(mean).sub(w.H[i]).mul(len);cum[i]+=ceil80(v);
   if(f(i,NZ).mul(R[l]).cmp(ONE)<0){const m=new F(-cum[i],FIX).div(R[l+1].sub(ONE));if(!worst||m.cmp(worst.m)<0)worst={m,i,l}}}});return worst}
function propose(l0,l1,D,NZ,K,M,n){const Dn=D.num(),R=[ONE];for(let j=1;j<n;j++){const q=f(Math.round(4000*(1+(Dn-1)*(j/n)**1.4)),4000);if(q.cmp(R[R.length-1])>0&&q.cmp(D)<0)R.push(q)}R.push(D);
 const pre=rows(l0,l1,R,NZ,M),rs=[],g=M/K;for(let i=0;i<NZ;i++){const c=new Float64Array(K);let A=0,H=0;for(let l=0;l<pre.length;l++){if(i/NZ*R[l].num()>=1)break;const w=pre[l],d=R[l+1].sub(R[l]).num(),t=w.tq.num();
   for(let j=0;j<K;j++){let s=0;for(let u=0;u<g;u++)s+=w.C[i*M+j*g+u];c[j]+=d*s*t}c[Math.floor(i*K/NZ)]-=d*w.B.num();A+=d*w.A[i].num();H+=d*w.H[i].num();
   const e=R[l+1].num()-1;rs.push({c:Array.from(c,v=>v/e),A:A/e,H:H/e})}}
 const s=require('./lp.js').solve(rs,K);const q=2**18;return{t:-s.t,pre,d:{l0:''+l0,l1:''+l1,D:''+D,R:R.map(String),NZ,M,om:s.w.map(v=>Math.min(2**26-1,Math.round(Math.max(0,v)*q))),a:Math.round(s.a*q)}}}
module.exports={verify,propose};
if(require.main===module){const fs=require('fs'),[,,mode,...a]=process.argv;
 if(mode==='check'){for(const L of fs.readFileSync(a[0],'utf8').trim().split('\n')){const d=JSON.parse(L),w=verify(d);console.log(w.m.cmp(ZERO)>0?'PASS':'FAIL','lam',d.l0,d.l1,'D<=',d.D,'margin',w.m.num().toFixed(5),'cell',w.i,'shell',w.l)}}
 else{ // find l0 l1 step (units 1/1000) D NZ K M shells outfile
  const[lo,hi,st]=a.map(Number),D=X.parse(a[3]),[NZ,K,M,n]=a.slice(4,8).map(Number);for(let x=lo;x<hi;x+=st){const t0=Date.now(),p=propose(f(x,1000),f(Math.min(hi,x+st),1000),D,NZ,K,M,n),w=verify(p.d,p.pre),ok=w.m.cmp(ZERO)>0;
   console.log(ok?'PASS':'FAIL',x,Math.min(hi,x+st),'D<=',a[3],'LP',p.t.toFixed(5),'exact',w.m.num().toFixed(5),(Date.now()-t0)+'ms');if(ok&&a[8])fs.appendFileSync(a[8],JSON.stringify(p.d)+'\n')}}}
