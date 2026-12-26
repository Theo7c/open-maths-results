// Run with node star.js 50 62 or node star.js 62 75
function star(start,end,N=36,M=84) {
 const sq=Math.sqrt, fl=Math.floor, ce=Math.ceil, max=Math.max,min=Math.min, S=1e10
 function check(c){if(!c)throw Error("range")}
 check(N<=40&&M<=90&&N>=20&&M>=30)
 function mesh(n){
   let out=[]
   for(let i=0;i<n;i++)for(let j=0;j<=i;j++){
     let z=n*n+i*i+j*j,w=ce((i===j?24:48)*n*S/(z*sq(z)))+1,r=ce(1414.4/sq(z))
     check(BigInt(w)**2n*BigInt(z)**3n>=BigInt((i===j?24:48)*n*S)**2n && r*r*z>=2000000)
     out.push([2*n,2*i+1,2*j+1,w,r])
   }
   return out
 }
 const P=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
 function norm(x){return x[0]**2+x[1]**2+x[2]**2}
 function profile(u,Y,exact){
   let m=Y.length,p=new Uint8Array(m*101),q=new Uint8Array(m*101)
   for(let i=0;i<m;i++){
     let y=Y[i],z=norm(u)*norm(y),s=2000/sq(z)
     for(let g of P){
       let a=u[0]*y[g[0]],b=u[1]*y[g[1]],c=u[2]*y[g[2]]
       for(let d of [a+b+c,a+b-c,a-b+c,a-b-c]){
         let t=fl(Math.abs(d)*s)
         if(exact){
           check(t<=2001&&max(0,t-1)**2*z<=4000000*d*d&&4000000*d*d<=(t+1)**2*z)
           p[min(100,fl((t+1+y[4])/20))*m+i]++
           q[max(0,fl((t-1-y[4])/20))*m+i]++
         }else p[fl(t/20)*m+i]++
       }
     }
   }
   for(let i=100*m-1;i>=0;i--){p[i]+=p[i+m];q[i]+=q[i+m]}
   return [p,q]
 }
 let U=mesh(N),Y=mesh(M),m=Y.length,W=Float64Array.from(Y,y=>y[3])
 check(W.reduce((a,b)=>a+b)*240<2**52)
 let corners=[[1,0,0],[1,1,0],[1,1,1]],small=mesh(12),h=small.length
 let C=corners.concat(mesh(4)).map(u=>profile(u,small,false)[0])
 let F=corners.map(u=>profile(u,Y,false)[0])
 function mix(a,b,k,l,mode,R,i,n){
   let x=k*R[0][a*n+i]+l*R[1][a*n+i]+(5-k-l)*R[2][a*n+i]
   let y=k*R[0][b*n+i]+l*R[1][b*n+i]+(5-k-l)*R[2][b*n+i]
   return mode===0?2*x:mode===1?2*y:mode===2?x+y:2*min(x,y)
 }
 let table=new Map(),rows=[]
 function cell(a,b){
   if(a>=100)return null
   let id=101*a+b
   if(table.has(id))return table.get(id)
   let best=Infinity,choice,v=new Uint8Array(h)
   for(let k=0;k<=5;k++)for(let l=0;l<=5-k;l++)for(let mode=0;mode<4;mode++){
     for(let i=0;i<h;i++)v[i]=mix(a,b,k,l,mode,C,i,h)
     let A=0,B=0
     for(let c of C){
       let x=0,y=0
       for(let i=0;i<h;i++){
         x+=max(0,10*c[a*h+i]-v[i])*small[i][3]
         y+=max(0,v[i]-10*c[b*h+i])*small[i][3]
       }
       A=max(A,x);B=max(B,y)
     }
     if(A+B<best){best=A+B;choice=[k,l,mode]}
   }
   let K=Uint8Array.from(Y,(_,i)=>mix(a,b,...choice,F,i,m))
   let o={a,b,K,X:0,Z:0}
   table.set(id,o);return o
 }
 const H=24000,L=20
 for(let i=start;i<end;i++)for(let j=0;j<24;j++){
   let A=733*j,terms=[]
   for(let k=0;k<L;k++){
     let a=fl(i*(H+A)*L/(H*L+A*(k+1))),b=ce((i+1)*H*L/(H*L+A*k))
     terms.push(cell(a,b))
   }
   rows.push({i,j,terms})
 }
 for(let u of U){
   let [p,q]=profile(u,Y,true)
   for(let o of table.values()){
     let x=0,y=0,s=o.a*m,t=o.b*m,K=o.K
     for(let i=0;i<m;i++){
       x+=max(0,10*p[s+i]-K[i])*W[i]
       y+=max(0,K[i]-10*q[t+i])*W[i]
     }
     o.X=max(o.X,x);o.Z=max(o.Z,y)
   }
 }
 // Outward rational arithmetic for all final bounds. Scale 10^10.
 const D=10000000000n, piLo=31415926535n,piHi=31415926536n
 const up=(x,y)=>(x+y-1n)/y
 function turn(a){
   let t=BigInt(ce(sq(10000-a*a)*1e5))
   check(t*t>=BigInt(10000-a*a)*D)
   return up(2n*7072n*t*D,10000n*BigInt(N)*10000000n)
 }
 for(let o of table.values()){
   let z=up(BigInt(o.X+o.Z),480n)+turn(o.a)+turn(o.b)
   let area=up(2n*piHi*BigInt(100-o.a),100n)
   o.bound=z<area?z:area
 }
 let scores={}
 for(let {i,j,terms} of rows){
   let B=733n*BigInt(j+1),G=BigInt(H*L),r=k=>G+B*BigInt(k)
   let num=0n
   for(let k=0;k<L;k++)if(terms[k])num+=terms[k].bound*(r(k+1)**3n-r(k)**3n)
   let V=100n*BigInt(H),v=t=>t>=V?0n:(V-t)**2n*(2n*V+t)
   let diff=t=>v(BigInt(t*H))-v(BigInt(t)*(BigInt(H)+B))
   let den=piLo*(diff(i)<diff(i+1)?diff(i):diff(i+1))
   let ratio=Number(up(num*V**3n*1000000n,den*G**3n))
   if(!scores[i]||ratio>scores[i][0])scores[i]=[ratio,j]
 }
 return [table.size,scores]
}

console.log(star(Number(process.argv[2]), Number(process.argv[3])))
