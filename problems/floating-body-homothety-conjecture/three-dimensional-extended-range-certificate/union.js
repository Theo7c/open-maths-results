// exact union: re-verifies zonal certificates' PASS lines and COVERED lines from out/. usage: node union.js
const fs=require('fs'),{f,parse}=require('./exact.js');const rd=p=>fs.readFileSync(p,'utf8').trim().split('\n');
const z=rd('out/zonal_check.out').map(s=>{const m=s.match(/^PASS lam (\S+) (\S+) D<= (\S+) margin/);if(!m)throw Error(s);return[1,2,3].map(i=>parse(m[i]))});
const t=[...rd('out/twocap_high.out'),...rd('out/twocap_low.out')].map(s=>{const m=s.match(/^COVERED lam (\d+) (\d+) \/1000 D (\S+) 913\/500 /);if(!m)throw Error(s);return[f(+m[1],1000),f(+m[2],1000),parse(m[3])]});
if(f(913,500).mul(f(913,500)).cmp(f(10,3))<0)throw Error('D range');
const P=[...new Set([...z,...t].flatMap(a=>[a[0]+'',a[1]+'']))].map(parse).sort((a,b)=>a.cmp(b)),I=[];
for(let i=0;i+1<P.length;i++){const a=P[i],b=P[i+1],in_=c=>c[0].cmp(a)<=0&&b.cmp(c[1])<=0;const ok=z.some(c=>in_(c)&&t.some(d=>in_(d)&&d[2].cmp(c[2])<=0));
 if(ok){if(I.length&&I[I.length-1][1].cmp(a)===0)I[I.length-1][1]=b;else I.push([a,b])}else console.log('gap',a+'',b+'')}
console.log('both tests cover lambda in',I.map(x=>`[${x[0]}, ${x[1]}] = [${x[0].num().toFixed(3)}, ${x[1].num().toFixed(3)}]`).join(' and '));
