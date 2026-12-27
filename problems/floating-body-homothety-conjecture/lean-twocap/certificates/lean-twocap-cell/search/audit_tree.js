// Audit, not used by Lean: reads the trees back from the generated TwoCapBlock<n>.lean files and re-evaluates every leaf
// on one thread with the integer program ../../sharp-ends-work/twocap2.js. usage: audit_tree.js FILE.lean ...
const fs=require('fs'),path=require('path'),{verify,CA}=require('../../sharp-ends-work/twocap2.js'),{parse,f,ONE,S}=require('../../sharp-ends-work/exact.js');
for(const file of process.argv.slice(2)){const src=fs.readFileSync(file,'utf8'),body=src.match(/def tree : Tree := ([\s\S]*?)\n\ntheorem count/)[1];
 const roots=[...src.matchAll(/⟨([\d/]+), ([\d/]+), ([\d/]+), ([\d/]+), 0, 1440⟩/g)].map(m=>m.slice(1).join(' '));if(new Set(roots).size!==1)throw Error('roots differ');
 const cl=[...src.matchAll(/\(h1 : \(([\d/]+) : ℝ\) ≤ lam\)\s*\(h2 : lam ≤ ([\d/]+)\) \(h3 : \(([\d/]+) : ℝ\) ≤ D\) \(h4 : D ≤ ([\d/]+)\)/g)].map(m=>m.slice(1).join(' '));
 if(cl.length!==1||cl[0]!==roots[0])throw Error('statement differs from root');
 const tk=body.match(/\(|\)|\.?[\w/-]+/g);let p=0,nA=0,nE=0,least=9,leastE=9,steps=0;
 const eat=t=>{if(tk[p++]!==t)throw Error('syntax '+t+' at '+p)},arg=()=>{if(tk[p]==='('){p++;const v=tk[p++];eat(')');return v}return tk[p++]};
 const sub=b=>{eat('(');node(b);eat(')')};
 function node(b){const k=tk[p++];
  if(k==='.emp'){nE++;const d=parse(CA[b[5]][0]).div(f(S)).mul(b[2]).sub(ONE);if(d.cmp(f(0))<=0)throw Error('empty cell fails');leastE=Math.min(leastE,d.num());return}
  if(k==='.acc'){const N=+arg(),m=+arg(),Q=[+arg(),+arg(),+arg()],g=verify(...b,Q,N,m);if(!(g>0)||23040%N||S%N||(Q[0]+Q[1])%3||b[4]<=0)throw Error('cell fails '+b);nA++;least=Math.min(least,g);steps+=2*N*N*m;return}
  const i={'.cutL':0,'.cutD':2,'.cutA':4}[k];if(i===undefined)throw Error('token '+k);const x=i===4?+arg():parse(arg()),l=b.slice(),r=b.slice();
  const c=(u,v)=>i===4?u-v:u.cmp(v);if(!(c(b[i],x)<0&&c(x,b[i+1])<0))throw Error('cut not inside');l[i+1]=x;r[i]=x;sub(l);sub(r)}
 node([...roots[0].split(' ').map(parse),0,1440]);if(p!==tk.length)throw Error('rest');
 console.log(`${path.basename(file)}: [${roots[0]}] accepted ${nA}, empty ${nE}, all pass; least relative margin ${least.toExponential(2)}, least D0 cos(a1) - 1 of an empty cell ${leastE.toExponential(2)}, shell steps ${steps}`)}
