// floating-point control of twocap2.verify (not part of the proof).
// 1. At random parameters inside random cells, J evaluated from the definition (separate code, midpoint mesh 96x192, closed-form radial integral, 200 radial points)
//    must have relative margin >= the certified one minus mesh noise. 2. Q=0 must often be rejected.
const X=require('./exact.js'),{verify,NA}=require('./twocap2.js'),{f,S}=X;let seed=12345;const rnd=()=>(seed=(seed*1103515245+12345)%2147483648)/2147483648;
function Jd(l,D,al,Q){const[A,B,C]=Q.map(v=>v/S),N=96;let tot=0;for(let i=0;i<N;i++){const z=(i+.5)/N;for(let j=0;j<2*N;j++){const ph=(j+.5)*Math.PI/(2*N),y=[Math.sqrt(1-z*z)*Math.cos(ph),Math.sqrt(1-z*z)*Math.sin(ph),z];
 const c=Math.abs(y[0]*Math.sin(al)+z*Math.cos(al)),q=A*y[0]**2+B*z*z+C*y[0]*z-(A+B)/3,F=p=>{const i3=t=>p>t?(p**3-Math.max(1,t)**3)/3:0;return .5*i3(l*D/c)-.5*i3(l/z)+q*(p**5-1)/5};
 // radial function of conv(B, +-Du1): cos(beta)=1/D, value 1/cos(beta-gamma) if gamma<beta
 const g=Math.acos(Math.min(1,c)),be=Math.acos(1/D),rc=g<be?1/Math.cos(be-g):1,rm=Math.max(rc,Math.min(D,1/z));let b=-9;for(let k=0;k<=200;k++)b=Math.max(b,F(rc+(rm-rc)*k/200));tot+=b}}
 const G=b=>b-b**3/3;return 1-4*tot/N*Math.PI/(2*N)/(Math.PI*(G(Math.min(1,l*D))-G(l)))}
let bad=0,n=0,rej=0,w=9;for(let t=0;t<40;t++){const hi=rnd()<.5,l0=hi?722+Math.floor(rnd()*36):390+Math.floor(rnd()*48),d0=Math.floor(1130+rnd()*650),i1=Math.floor(Math.acos(1000/d0)/(Math.PI/2)*NA+rnd()*400)+20;if(i1>NA)continue;
 const q=[3*Math.round(-.3*S/3*(1+rnd()*.3)),3*Math.round(.5*S/3*(1+rnd()*.3)),Math.round(-.4*S*rnd())],v=verify(f(l0,1000),f(l0+2,1000),f(d0,1000),f(d0+10,1000),i1-16,i1,q,128,16);
 const l=(l0+2*rnd())/1000,D=(d0+10*rnd())/1000,al=(i1-16*rnd())/NA*Math.PI/2,j=Jd(l,D,al,q);n++;if(j<v)bad++;w=Math.min(w,j-v);if(verify(f(l0,1000),f(l0+2,1000),f(d0,1000),f(d0+10,1000),i1-16,i1,[0,0,0],128,16)<0)rej++}
console.log('random cells',n,'certified margin above true margin:',bad,'least (true - certified)',w.toFixed(4),'| Q=0 rejected',rej);
