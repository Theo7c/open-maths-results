// for each lambda cell of width 2/1000 keep the largest D in the list whose certificate passes exactly
const Z=require('./zonal.js'),{f,parse}=require('./exact.js'),fs=require('fs');const[,,lo,hi,out]=process.argv;
for(let x=+lo;x<+hi;x+=2){let done=false;for(const D of['6/5','23/20','9/8','11/10']){for(const[NZ,K,M,n]of[[256,64,512,36],[512,128,1024,48]]){const p=Z.propose(f(x,1000),f(x+2,1000),parse(D),NZ,K,M,n);if(p.t<4e-4)continue;const w=Z.verify(p.d,p.pre);
 if(w.m.n>0n){fs.appendFileSync(out,JSON.stringify(p.d)+'\n');console.log(x,x+2,D,w.m.num().toFixed(5));done=true;break}}if(done)break}if(!done)console.log(x,'FAIL')}
