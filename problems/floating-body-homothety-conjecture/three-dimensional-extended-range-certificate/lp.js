// max c.x, Ax<=b (b>=0), x>=0 ; dense tableau. returns {val,dual}
function simplex(A,b,c){const m=A.length,n=c.length;const T=A.map((r,i)=>{const t=new Float64Array(n+1);t.set(r);t[n]=b[i];return t});
 const z=new Float64Array(n+1);for(let j=0;j<n;j++)z[j]=-c[j];
 // track dual by condensed tableau (swap)
 const B=Array.from({length:m},(_,i)=>n+i),N=Array.from({length:n},(_,j)=>j);
 let it=0;for(;it<20000;it++){let q=-1,best=-1e-9;for(let j=0;j<n;j++)if(z[j]<best){best=z[j];q=j}
  if(q<0)break;let p=-1,rt=Infinity;for(let i=0;i<m;i++)if(T[i][q]>1e-9){const v=T[i][n]/T[i][q];if(v<rt-1e-15||(v<rt+1e-15&&p>=0&&T[i][q]>T[p][q])){rt=v;p=i}}
  if(p<0)return{val:Infinity};
  const P=T[p],pv=P[q];for(let j=0;j<=n;j++)P[j]/=pv;P[q]=1/pv;
  const el=(R)=>{const f=R[q];if(f===0)return;for(let j=0;j<=n;j++)R[j]-=f*P[j];R[q]=-f/pv};
  for(let i=0;i<m;i++)if(i!==p)el(T[i]);el(z);const t=B[p];B[p]=N[q];N[q]=t}
 const dual=new Float64Array(m);for(let j=0;j<n;j++)if(N[j]>=n)dual[N[j]-n]=z[j];return{val:z[n],dual,it}}
// min t: C w + a A - H <= t, mean(w)=1, w,a>=0. rows: {c:[K],A,H}
function solve(rows,K){const n=rows.length;let cm=0,hm=0;for(const r of rows){for(const v of r.c)cm=Math.min(cm,v);hm=Math.max(hm,r.H)}
 cm=-cm+1;hm=hm+1;const M=[];for(let j=0;j<K;j++){const t=new Float64Array(n+1);for(let i=0;i<n;i++)t[i]=-(rows[i].c[j]+cm);t[n]=1;M.push(t)}
 const e=new Float64Array(n+1);for(let i=0;i<n;i++)e[i]=-rows[i].A;M.push(e);const o=new Float64Array(n+1).fill(1);o[n]=0;M.push(o);
 const b=M.map((_,i)=>i<=K?1e-7*(1+((i*7919)%101)/101):1);const c=new Float64Array(n+1);for(let i=0;i<n;i++)c[i]=hm-rows[i].H;c[n]=K;
 const s=simplex(M,b,c);if(!s.dual)return s;const w=Array.from(s.dual.slice(0,K)),a=s.dual[K];
 let t=-1e9,ar=-1;const mw=w.reduce((x,y)=>x+y,0)/K;for(let i=0;i<K;i++)w[i]/=mw;rows.forEach((r,i)=>{let v=a*r.A-r.H;for(let j=0;j<K;j++)v+=w[j]*r.c[j];if(v>t){t=v;ar=i}});
 return{t,w,a,ar,it:s.it}}
module.exports={solve}
