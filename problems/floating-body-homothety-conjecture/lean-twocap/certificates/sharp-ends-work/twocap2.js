// Sharpened two-cap test (T*), see note. verify(): integers held in doubles below 2^53, BigInt fractions. Q comes from floats, untrusted.
const X=require('./exact.js');const{f,ONE,ZERO,max,min,S,dn,up,isq,cosB,edges}=X,H=S/2,NA=1440;
const CA=[],SA=[];for(let i=0;i<=NA;i++)CA.push(cosB(f(i,2*NA)));for(let i=0;i<=NA;i++)SA.push(CA[NA-i]);
const mesh={};function getMesh(N){if(mesh[N])return mesh[N];const E=edges(N),n=2*N,C=[];for(let j=0;j<=n;j++)C.push(cosB(f(j,n)));
 const X0=new Float64Array(N*n),X1=new Float64Array(N*n);
 for(let i=0;i<N;i++)for(let j=0;j<n;j++){const cl=C[j+1][0],ch=C[j][1],ql=E.lo[i+1],qh=E.hi[i];X0[i*n+j]=Math.floor((cl>=0?ql*cl:qh*cl)/S);X1[i*n+j]=Math.ceil((ch>=0?qh*ch:ql*ch)/S)}
 return mesh[N]={z:E.z,X0,X1}}
const sq=q=>q.mul(q);
// true => no non-ball solution with lam in [l0,l1], D in [D0,D1], alpha in [i0,i1]*(pi/2)/NA. Returns relative margin (sign exact)
function verify(l0,l1,D0,D1,i0,i1,Q,N,m){
 const[A,B,C]=Q,K=-(A+B)/3;if(![A,B,C,K].every(v=>Number.isInteger(v)&&Math.abs(v)<=8*S))throw Error('Q');
 if(!(D0.cmp(ONE)>0&&D1.cmp(D0)>=0&&D1.cmp(f(2))<0&&l0.cmp(ZERO)>0&&l1.cmp(l0)>=0&&l1.cmp(ONE)<0&&N<=512&&m<=64&&i0>=0&&i1>i0&&i1<=NA))throw Error('cell');
 const e0=D0.sub(ONE),e1=D1.sub(ONE),a=[],b=[],rl=[],r2l=[],r2h=[],cs=[];let rhs=ZERO;
 const s=isq((sq(D0).sub(ONE)).mul(f(BigInt(S)*BigInt(S))).ceil())+1n,SS=f(BigInt(S)*BigInt(S));
 for(let l=0;l<m;l++){const t0=f(l,m),t1=f(l+1,m),R0=ONE.add(t0.mul(e0)),R1=ONE.add(t1.mul(e1));
  a.push(dn(l0.mul(D0).div(ONE.add(t1.mul(e0)))));b.push(up(l1.div(R0)));rl.push(dn(R0));r2l.push(dn(sq(R0)));r2h.push(up(sq(R1)));
  const g=q=>q.mul(ONE.sub(sq(q.mul(R1))));rhs=rhs.add(max(ZERO,min(g(l0),g(l1))));
  // least integer c>=S/D0 with R1*(c + sqrt(1-c^2)*sqrt(D0^2-1)) <= D0 : then the point at radius R1 lies in conv(B, +-D u1)
  const good=c=>{const w=BigInt(S)**2n-BigInt(c)**2n,q=isq(w)+1n;return R1.mul(f(BigInt(c)*BigInt(S)+q*s)).cmp(D0.mul(SS))<=0};
  let lo=up(ONE.div(D0)),hi=S;if(!good(hi))cs.push(Infinity);else if(good(lo))cs.push(lo);else{while(hi-lo>1){const h=Math.floor((lo+hi)/2);if(good(h))hi=h;else lo=h}cs.push(hi)}}
 const{z:Z,X0,X1}=getMesh(N),n=2*N,da=f(i1-i0,NA).mul(f(1571,1000)),ex=up(sq(da).div(f(8)))+2;
 const c00=CA[i0][0],c01=CA[i0][1],s00=SA[i0][0],s01=SA[i0][1],c10=CA[i1][0],c11=CA[i1][1],s10=SA[i1][0],s11=SA[i1][1];
 const fl=Math.floor,ce=Math.ceil;let tot=0;
 for(let i=0;i<N;i++){const z0=Z[i],z1=Z[i+1],zz0=fl(z0*z0/S),zz1=ce(z1*z1/S),Bz=B>0?B*zz1:B*zz0;let ls=0;while(ls<m&&z0*rl[ls]<=S*S)ls++;
  const u0l=fl(c00*z0/S),u0h=ce(c01*z1/S),u1l=fl(c10*z0/S),u1h=ce(c11*z1/S);
  for(let j=0;j<n;j++){const x0=X0[i*n+j],x1=X1[i*n+j];let xx0,xx1;if(x0>=0){xx0=fl(x0*x0/S);xx1=ce(x1*x1/S)}else if(x1<=0){xx0=fl(x1*x1/S);xx1=ce(x0*x0/S)}else{xx0=0;xx1=ce(Math.max(x0*x0,x1*x1)/S)}
   const p0=x0>=0?x0*z0:x0*z1,p1=x1>=0?x1*z1:x1*z0;
   const Qm=K+ce((A>0?A*xx1:A*xx0)/S)+ce(Bz/S)+ce((C>0?C*ce(p1/S):C*fl(p0/S))/S);
   const v0l=u0l+fl((x0>=0?s00*x0:s01*x0)/S),v0h=u0h+ce((x1>=0?s01*x1:s00*x1)/S),v1l=u1l+fl((x0>=0?s10*x0:s11*x0)/S),v1h=u1h+ce((x1>=0?s11*x1:s10*x1)/S);
   const cM=Math.max(v0h,v1h,-v0l,-v1l)+ex,cm=(v0l>0&&v1l>0)?Math.min(v0l,v1l):(v0h<0&&v1h<0)?Math.min(-v0h,-v1h):0;
   let cum=0,best=-Infinity,inC=true;
   for(let l=0;l<ls;l++){if(inC&&cm<cs[l]){inC=false;best=cum}
    let k=(cM>=a[l]?H:0)-(z0>=b[l]?H:0)+ce(Qm*(Qm>0?r2h[l]:r2l[l])/S);cum+=ce(k*(k>0?r2h[l]:r2l[l])/S);if(!inC&&cum>best)best=cum}
   if(inC)best=cum;tot+=best}}
 if(Math.abs(tot)>2**52)throw Error('range');
 const lhs=f(BigInt(tot)*4n,BigInt(N)*BigInt(n)*BigInt(S)),d=rhs.sub(lhs);return d.cmp(ZERO)>0?Math.max(1e-12,d.num()/rhs.num()):-Math.max(1e-12,rhs.cmp(ZERO)>0?-d.num()/rhs.num():9)}
module.exports={verify,CA,NA};
