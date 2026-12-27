// Order-free search for D(k). Claim proved per set h: "no smallest failing array contains h". usage: forb k seconds maxlevel [rules: digits 1,2] [seed]
use std::collections::HashMap; use std::time::Instant;
#[derive(Default,Clone,Copy)] struct Fx(u64);
impl std::hash::Hasher for Fx{ fn finish(&self)->u64{self.0^(self.0>>29)} fn write(&mut self,b:&[u8]){for c in b.chunks(8){let mut x=0u64;for &y in c{x=x<<8|y as u64;}self.write_u64(x);}} fn write_u64(&mut self,x:u64){self.0=(self.0.rotate_left(5)^x).wrapping_mul(0x517cc1b727220a95);} fn write_u128(&mut self,x:u128){self.write_u64(x as u64);self.write_u64((x>>64) as u64)} }
type HM<K,V>=HashMap<K,V,std::hash::BuildHasherDefault<Fx>>;
type Net=[i8;32]; type Key=(u128,u128,u128,u128); // key: up to 15 type indices, low byte = length
fn mix(a:u64,b:u64)->u64{let x=(a^b.rotate_left(23)).wrapping_mul(0x9E3779B97F4A7C15);x^(x>>31)}
const TB:usize=18;
struct C{k:usize,nt:usize,st:Vec<i32>,b:Vec<u32>,id:Vec<[u8;256]>,nets:Vec<Vec<Net>>,cp:Vec<Net>,cm:Vec<Net>,vec:Vec<[i32;9]>,cap:u64,nodes:u64,bud:u64,sup:Vec<Vec<i16>>,cnt:[u64;6],hs:Vec<Vec<u64>>,he:[u64;32],tb:Vec<u64>,tk:(u8,u8),tot:u64,lc:Vec<usize>,l3:Vec<u64>,t3:Vec<u64>,bm:Vec<u64>,k3:Vec<u8>}
#[derive(Clone,Copy)] struct G{s:i32,p:[u8;8]} // row i goes to position p[i], sign s
impl C{
 fn map(&self,g:&G,t:usize)->usize{let mut x=0u32;let b=if g.s>0{self.b[t]}else{!self.b[t]};for i in 0..self.k{x|=(b>>i&1)<<g.p[i];}self.id[(self.st[t]*g.s+1) as usize][x as usize] as usize}
 fn canon(&self,h:&[u8])->(Key,G){let mut best:(Key,G)=((u128::MAX,0,0,0),G{s:1,p:[0;8]});
  for s in [1i32,-1]{ let col0=vec![0u64;self.k]; self.go(h,s,col0,&mut best);} best}
 fn go(&self,h:&[u8],s:i32,mut col:Vec<u64>,best:&mut (Key,G)){ let k=self.k; let n=h.len();
  let bit=|j:usize,i:usize|->u64{let x=self.b[h[j] as usize]>>i&1;(if s>0{x}else{1-x}) as u64};
  let mut cc=vec![0u64;n];
  for _ in 0..3{ for j in 0..n{let mut a=mix(77,(self.st[h[j] as usize]*s+1) as u64);let mut q=0u64;for i in 0..k{q=q.wrapping_add(mix(col[i],bit(j,i)+5));}a=mix(a,q);cc[j]=a;}
   for i in 0..k{let mut q=0u64;for j in 0..n{q=q.wrapping_add(mix(cc[j],bit(j,i)+9));}col[i]=mix(col[i],q);} }
  let mut o:Vec<usize>=(0..k).collect();o.sort_by_key(|&i|col[i]);
  // find first tied class with non-identical rows
  let row=|i:usize|->u64{(0..n).fold(0,|a,j|a*2+bit(j,i))};
  let mut i=0;while i<k{let mut j=i+1;while j<k&&col[o[j]]==col[o[i]]{j+=1;} if j-i>1{let r0=row(o[i]);if (i+1..j).any(|x|row(o[x])!=r0){let mut seen=vec![];for x in i..j{let r=row(o[x]);if seen.contains(&r){continue;}seen.push(r);let mut c2=col.clone();for y in i..j{if row(o[y])==r{c2[o[y]]=mix(c2[o[y]],12345);}}self.go(h,s,c2,best);}return;}}i=j;}
  let mut g=G{s,p:[0;8]};for (x,&i) in o.iter().enumerate(){g.p[i]=x as u8;}
  let mut m=[0u8;64];for j in 0..n{m[j]=self.map(&g,h[j] as usize) as u8;}m[..n].sort_unstable();assert!(n<=61);let mut key=(0u128,0u128,0u128,0u128);for j in 0..n{let x=m[j] as u128+1;if j<15{key.0=key.0<<8|m[j] as u128;}else if j<31{key.1|=x<<(8*(j-15));}else if j<47{key.2|=x<<(8*(j-31));}else{key.3|=x<<(8*(j-47));}}key.0=key.0<<8|n as u128;
  if key<best.0{*best=(key,g);} }
 fn member(&mut self,t:&Net,h:&[u8])->bool{ // t in net(h)? "true" up to a 64-bit linear hash on the last two columns; "false" may also mean node cap
  let n=h.len();if n<3{return self.slow(t,h);}
  let(a,b)=(h[n-2],h[n-1]);if self.tk!=(a,b){self.tk=(a,b);self.tb.iter_mut().for_each(|x|*x=0);for x in 0..self.hs[a as usize].len(){for y in 0..self.hs[b as usize].len(){let z=self.hs[a as usize][x].wrapping_add(self.hs[b as usize][y])|1;let mut i=(z>>50) as usize;while self.tb[i]!=0&&self.tb[i]!=z{i=(i+1)&16383;}self.tb[i]=z;}}}
  let mut p=[[0i8;32];64];let mut m=[[0i8;32];64];for j in (0..n).rev(){for e in 0..32{p[j][e]=p[j+1][e]+self.cp[h[j] as usize][e];m[j][e]=-(-m[j+1][e]+self.cm[h[j] as usize][e]);}}
  let z=(0..32).fold(0u64,|z,e|z.wrapping_add((t[e] as i64 as u64).wrapping_mul(self.he[e])));
  self.nodes=0;let r=unsafe{use std::arch::x86_64::*;self.dfs(_mm256_loadu_si256(t.as_ptr() as *const __m256i),z,h,0,&p,&m)};self.bud+=self.nodes;self.tot+=self.nodes;r}
 fn prep3(&mut self,g:&[u8]){if self.k3==g{return;}self.k3=g.to_vec();
  let mut trip=|x:&[u8]|->Vec<u64>{let(a,b,c)=(&self.hs[x[0] as usize],&self.hs[x[1] as usize],&self.hs[x[2] as usize]);let mut p:Vec<u64>=Vec::with_capacity(a.len()*b.len());for u in a{for v in b{p.push(u.wrapping_add(*v));}}p.sort_unstable();p.dedup();let mut o=Vec::with_capacity(p.len()*c.len());for u in &p{for v in c{o.push(u.wrapping_add(*v));}}o};
  let t=trip(&g[..3]);let mut l=vec![];for u in &self.hs[g[3] as usize]{for v in &self.hs[g[4] as usize]{l.push(u.wrapping_add(*v));}}l.sort_unstable();l.dedup();self.l3=l;self.t3.iter_mut().for_each(|x|*x=0);self.bm.iter_mut().for_each(|x|*x=0);
  for z in t{let z=z|1;self.bm[(z>>49) as usize]|=1<<(z>>43&63);let mut i=(z>>(64-TB)) as usize;while self.t3[i]!=0&&self.t3[i]!=z{i=(i+1)&((1<<TB)-1);}self.t3[i]=z;}}
 fn mem3(&mut self,t:&Net)->bool{let z=(0..32).fold(0u64,|z,e|z.wrapping_add((t[e] as i64 as u64).wrapping_mul(self.he[e])));
  let l5=&self.hs[self.k3[5] as usize];for x in &self.l3{let z=z.wrapping_sub(*x);for y in l5{let q=z.wrapping_sub(*y)|1;if self.bm[(q>>49) as usize]>>(q>>43&63)&1==1{let mut i=(q>>(64-TB)) as usize;loop{let w=self.t3[i];if w==q{return true;}if w==0{break;}i=(i+1)&((1<<TB)-1);}}}}false}
 fn slow(&self,t:&Net,h:&[u8])->bool{let c=h[0] as usize;if h.len()==1{return self.nets[c].contains(t);}self.nets[c].iter().any(|x|{let mut q=*t;for e in 0..32{q[e]-=x[e];}self.slow(&q,&h[1..])})}
 #[target_feature(enable="avx2")] unsafe fn dfs(&mut self,r:std::arch::x86_64::__m256i,z:u64,h:&[u8],j:usize,p:&[Net;64],m:&[Net;64])->bool{ use std::arch::x86_64::*;self.nodes+=1;if self.nodes>self.cap{return false;}
  if j+2==h.len(){let z=z|1;let mut i=(z>>50) as usize;loop{let q=*self.tb.get_unchecked(i);if q==z{return true;}if q==0{return false;}i=(i+1)&16383;}}
  let c=h[j] as usize;let pp=_mm256_loadu_si256(p[j+1].as_ptr() as *const __m256i);let mm=_mm256_loadu_si256(m[j+1].as_ptr() as *const __m256i);
  let np=self.nets[c].as_ptr();let hp=self.hs[c].as_ptr();
  for x in 0..self.nets[c].len(){let q=_mm256_sub_epi8(r,_mm256_loadu_si256(np.add(x) as *const __m256i));let bad=_mm256_or_si256(_mm256_cmpgt_epi8(q,pp),_mm256_cmpgt_epi8(mm,q));if _mm256_testz_si256(bad,bad)==1&&self.dfs(q,z.wrapping_sub(*hp.add(x)),h,j+1,p,m){return true;}}
  false}
 fn sum(&self,h:&[u8])->[i32;9]{let mut s=[0;9];for &x in h{for i in 0..9{s[i]+=self.vec[x as usize][i];}}s}
 // local search for net t from columns h; exact when it returns true
 fn local(&mut self,t:&Net,h:&[u8],steps:usize,rs:&mut u64)->bool{let n=h.len();let mut rnd=||{*rs^=*rs<<13;*rs^=*rs>>7;*rs^=*rs<<17;(*rs>>8) as usize};
  let mut ch:Vec<usize>=h.iter().map(|&c|rnd()%self.nets[c as usize].len()).collect();let mut r=[0i8;32];for e in 0..32{r[e]=-t[e];for j in 0..n{r[e]+=self.nets[h[j] as usize][ch[j]][e];}}
  let mut last=n;for st in 0..steps{if r.iter().all(|&x|x==0){self.lc=ch;return true;}let j=rnd()%n;if j==last{continue;}last=j;let l=&self.nets[h[j] as usize];for e in 0..32{r[e]-=l[ch[j]][e];}
   let mut b=(i32::MAX,0);let temp=if st%64==0{40}else{3};for x in 0..l.len(){let y=&l[x];let mut q=0i32;for e in 0..32{let z=(r[e]+y[e]) as i32;q+=z*z;}let q=q*4+(rnd()%temp) as i32;if q<b.0{b=(q,x);}}
   ch[j]=b.1;for e in 0..32{r[e]+=l[b.1][e];}}
  false}
 fn supsum(&self,h:&[u8])->Vec<i16>{let mut a=vec![0i16;512];for &x in h{for(p,q) in a.iter_mut().zip(&self.sup[x as usize]){*p+=*q;}}a}
 fn typ(&self,s:&[i32;9])->Option<usize>{if s[0].abs()>1{return None;}let mut b=0;for i in 0..self.k{if s[i+1].abs()!=1{return None;}if s[i+1]>0{b|=1<<i;}}let x=self.id[(s[0]+1) as usize][b];if x==255{None}else{Some(x as usize)}}
 // 0 unknown, 1 zero-sum solved, 2 replaceable by 1, 3 replaceable by 2
 fn direct(&mut self,h:&[u8],r1:bool,r2:bool)->u8{let s=self.sum(h);let n=h.len();
  self.bud=0;let bmax=2_000_000u64;let mut g=h.to_vec(); g.sort_by_key(|&x|self.nets[x as usize].len());
  if s.iter().all(|&x|x==0){let mut rs=0x1234567u64+h[0] as u64;for _ in 0..200{if self.local(&[0;32],&g,3000,&mut rs){return 1;}}let c=self.cap;self.cap=3_000_000_000;let ok=self.member(&[0;32],&g);let hit=self.nodes>self.cap;self.cap=c;if !ok&&hit{println!("UNRESOLVED closed array {:?}",h.iter().map(|&x|(self.st[x as usize],self.b[x as usize])).collect::<Vec<_>>());return 1;}if !ok{println!("!!!! FAILING ARRAY {:?}",h.iter().map(|&x|(self.st[x as usize],self.b[x as usize])).collect::<Vec<_>>());std::process::exit(7);}return 1;}
  if n%2==1{if !r1||n<3{return 0;} if let Some(t)=self.typ(&s){let sp=self.supsum(h);if sp.iter().zip(&self.sup[t]).any(|(a,b)|b>a){self.cnt[0]+=1;return 0;}self.cnt[1]+=1;let l=self.nets[t].clone();let mut rs=0x55aa77u64;for x in &l{let ok=if n>=9{self.local(x,&g,1500,&mut rs)||self.local(x,&g,3000,&mut rs)}else{self.member(x,&g)||(n==7&&self.nodes>self.cap&&self.local(x,&g,1000,&mut rs))};if !ok{return 0;}}return 2;}return 0;}
  if !r2||n<4||s.iter().any(|x|x.abs()>2){return 0;}
  let sp=self.supsum(h);for w in 0..self.nt{let mut d=s;for i in 0..9{d[i]-=self.vec[w][i];}if let Some(u)=self.typ(&d){if u<w{continue;} {let(x,y)=(&self.sup[w],&self.sup[u]);let mut bad=false;for i in 0..512{bad|=x[i]+y[i]>sp[i];}if bad{self.cnt[2]+=1;continue;}} self.cnt[3]+=1;
    let (a,b)=(self.nets[w].clone(),self.nets[u].clone());let mut ok=true;let tot=a.len()*b.len();let mk=|z:usize|->Net{let(x,y)=(&a[z/b.len()],&b[z%b.len()]);let mut t=*x;for e in 0..32{t[e]+=y[e];}t};
    let mut z=0usize;for _ in 0..60{z=(z+7919)%tot;if !(if n==6{self.prep3(&g);self.mem3(&mk(z))}else{self.member(&mk(z),&g)}){ok=false;break;}} if !ok{continue;}
    let mut ts:Vec<Net>=(0..tot).map(|z|mk(z)).collect();ts.sort_unstable();ts.dedup();
    for t in &ts{if self.bud>bmax{self.cnt[5]+=1;ok=false;break;} if !(if n==6{self.mem3(t)}else{self.member(t,&g)}){ok=false;break;}} if self.bud>bmax{return 0;} if ok{self.cnt[4]+=1;return 3;}}}
  0}
}
fn unkey(k:Key)->Vec<u8>{let n=(k.0&255) as usize;let a=n.min(15);let mut v:Vec<u8>=(0..a).map(|j|(k.0>>(8*(a-j)) &255) as u8).collect();for j in a..n{let x=if j<31{k.1>>(8*(j-15))}else if j<47{k.2>>(8*(j-31))}else{k.3>>(8*(j-47))};v.push((x&255) as u8-1);}v}
fn main(){let a:Vec<String>=std::env::args().collect();let k:usize=a[1].parse().unwrap();let tl:f64=a[2].parse().unwrap();let ml:usize=a[3].parse().unwrap();let base:f64=a.get(5).map_or(1.5,|x|x.parse().unwrap());let sub:usize=a.get(6).map_or(6,|x|x.parse().unwrap());let _samp:usize=a.get(7).map_or(usize::MAX,|x|x.parse().unwrap());let rules=a.get(4).cloned().unwrap_or("12".into());let(r1,r2)=(rules.contains('1'),rules.contains('2'));let t0=Instant::now();
 let mut c=C{k,nt:0,st:vec![],b:vec![],id:vec![[255;256];3],nets:vec![],cp:vec![],cm:vec![],vec:vec![],cap:20000,nodes:0,bud:0,sup:vec![],cnt:[0;6],hs:vec![],he:[0;32],tb:vec![0;1<<14],tk:(255,255),tot:0,lc:vec![],l3:vec![],t3:vec![0;1<<TB],bm:vec![0;1<<15],k3:vec![]};
 let mut ei=[[0usize;8];8];let mut e=0;for i in 0..k{for j in i+1..k{ei[i][j]=e;e+=1;}}
 for st in [1i32,0,-1]{for b in 0..1u32<<k{if 2*b.count_ones() as i32-(k as i32)== -2*st{c.id[(st+1) as usize][b as usize]=c.nt as u8;c.nt+=1;c.st.push(st);c.b.push(b);let mut v=[0;9];v[0]=st;for i in 0..k{v[i+1]=if b>>i&1==1{1}else{-1};}c.vec.push(v);
  let mut up:Vec<i32>=(0..k as i32).filter(|i|b>>i&1==1).collect();let mut dn:Vec<i32>=(0..k as i32).filter(|i|b>>i&1==0).collect();if st>0{up.push(-1);up.push(-1);}if st<0{dn.push(-1);dn.push(-1);}
  let mut o:Vec<Net>=vec![];fn go(up:&Vec<i32>,dn:&mut Vec<i32>,i:usize,ei:&[[usize;8];8],x:Net,o:&mut Vec<Net>){if i==up.len(){o.push(x);return;}for j in i..dn.len(){dn.swap(i,j);let(p,q)=(up[i],dn[i]);let mut y=x;if p>=0&&q>=0{if p<q{y[ei[p as usize][q as usize]]+=1}else{y[ei[q as usize][p as usize]]-=1}}go(up,dn,i+1,ei,y,o);dn.swap(i,j);}}
  go(&up,&mut dn,0,&ei,[0;32],&mut o);o.sort();o.dedup();let(mut cp,mut cm)=([0i8;32],[0i8;32]);for x in &o{for e in 0..32{cp[e]=cp[e].max(x[e]);cm[e]=cm[e].max(-x[e]);}}c.nets.push(o);c.cp.push(cp);c.cm.push(cm);}}}
 {let mut r=777u64;let mut rr=move||{r^=r<<13;r^=r>>7;r^=r<<17;r};let ne=(k*(k-1)/2) as u64;let mut ws:Vec<Net>=vec![];for e in 0..ne as usize{for sg in [1i8,-1]{let mut w=[0;32];w[e]=sg;ws.push(w);}}
  while ws.len()<512{let mut w=[0i8;32];for _ in 0..2+rr()%5{w[(rr()%ne) as usize]=if rr()&1==0{1}else{-1};}ws.push(w);}
  for t in 0..c.nt{c.sup.push(ws.iter().map(|w|c.nets[t].iter().map(|x|(0..32).map(|e|w[e] as i16*x[e] as i16).sum::<i16>()).max().unwrap()).collect());}}
 {let mut r=99u64;for e in 0..32{r^=r<<13;r^=r>>7;r^=r<<17;c.he[e]=r.wrapping_mul(0x9E3779B97F4A7C15);}
  for t in 0..c.nt{let v:Vec<u64>=c.nets[t].iter().map(|x|(0..32).fold(0u64,|z,e|z.wrapping_add((x[e] as i64 as u64).wrapping_mul(c.he[e])))).collect();c.hs.push(v);}}
 let nt=c.nt; println!("k={} types {}",k,nt);


 // DFS usage: dfs k seconds maxlevel rules base sub(ignored) M seed order mode [root]   mode: est | root (solve one root completely) | rootlist
 let m:usize=a[7].parse().unwrap();let seed:u64=a[8].parse().unwrap();let two=rules.contains('2');let ord:String=a[9].clone();let mode:String=a[10].clone();let _=(r1,r2,sub);
 type M=[u64;4];
 struct S{status:HM<Key,u8>,six:HM<Key,bool>,tab:HM<Key,Vec<u32>>,rank:HM<Key,u32>,base:f64,two:bool,ord:String,nsix:usize,tsix:f64,rng:u64,cut2:usize,reps:usize,closed:usize,l2:usize,lmax:usize,nlong:usize,ftmax:usize,fts:usize,lz:usize,zmax:usize,nnew:usize,lf:[i32;9],why:Vec<(char,u64)>}
 impl S{fn rnd(&mut self)->u64{let r=&mut self.rng;*r^=*r<<13;*r^=*r>>7;*r^=*r<<17;*r>>8}}
 fn has(m:&M,v:usize)->bool{m[v>>6]>>(v&63)&1==1} fn put(m:&mut M,v:usize){m[v>>6]|=1<<(v&63);}
 // node: h (last column newest), km = excluded types inherited, own = rank of its root (u32::MAX above the roots). Returns None if h itself is excluded by rule 2, else children in processing order with their masks.
 fn node(c:&mut C,s:&mut S,h:&[u8],km0:&M,ex0:&M,own:u32,fresh:bool)->Option<Vec<(u8,M,M)>>{let nt=c.nt;let k=c.k;let l=h.len();let mut km=*km0;let sh=c.sum(h);
  if l>=s.lmax{let mut m:std::collections::BTreeMap<u8,usize>=Default::default();for q in h{*m.entry(*q).or_default()+=1;}println!("LONG {} sum {:?}: {}",l,sh,m.iter().map(|(q,n)|format!("{}x{}{}",n,["Q","0","P"][(c.st[*q as usize]+1) as usize],(0..k).map(|i|if c.b[*q as usize]>>i&1==1{'+'}else{'-'}).collect::<String>())).collect::<Vec<_>>().join(" "));s.nlong+=1;if s.nlong>=3{std::process::exit(3);}}assert!(l<60);
  // index lists of size z; at a non-root only those containing the newest column
  let combos=|z:usize|->Vec<u64>{let mut o=vec![];if z>l{return o;}let(a,b,add)=if fresh{(l,z,0u64)}else{(l-1,z-1,1u64<<(l-1))};if b==0{o.push(add);return o;}if b>a{return o;}let mut x:u64=(1<<b)-1;while x<1<<a{o.push(x|add);let y=x&x.wrapping_neg();let r=x+y;x=(((r^x)>>2)/y)|r;}o};
  let sub=|u:u64|->Vec<u8>{(0..l).filter(|j|u>>j&1==1).map(|j|h[j]).collect()};
  let cv=c.vec.clone();let sumu=|u:u64|->[i32;9]{let mut x=[0i32;9];let mut w=u;while w>0{let j=w.trailing_zeros() as usize;w&=w-1;for i in 0..9{x[i]+=cv[h[j] as usize][i];}}x};
  // zero-sum subsets: all subset sums, packed, each with one index mask
  let full=if l==0{0u64}else{(1u64<<l)-1};
  let pack=|x:&[i32;9]|->i64{x.iter().fold(0i64,|a,y|a*128+*y as i64)};{let mut zs:HM<i64,u64>=HM::default();for (j,&q) in h.iter().enumerate(){let p=pack(&c.vec[q as usize]);let o:Vec<(i64,u64)>=zs.iter().map(|(x,m)|(x+p,m|1<<j)).collect();for(x,m) in o{zs.entry(x).or_insert(m);}zs.entry(p).or_insert(1<<j);}
   let tot=pack(&sh);for v in 0..nt{let p=-pack(&c.vec[v]);if let Some(&m)=zs.get(&p){if p==tot&&m==full{let mut q=h.to_vec();q.push(v as u8);let key=c.canon(&q).0;if !s.status.contains_key(&key){let r=c.direct(&unkey(key),true,false);s.status.insert(key,r);s.closed+=1;}}if !has(&km,v){put(&mut km,v);s.why[v]=('Z',m);}}}}
  if own<u32::MAX{for u in combos(3){let(k0,g)=c.canon(&sub(u));if !s.tab.contains_key(&k0){let q=unkey(k0);let t:Vec<u32>=(0..nt).map(|v|{let mut q=q.clone();q.push(v as u8);*s.rank.get(&c.canon(&q).0).unwrap_or(&u32::MAX)}).collect();s.tab.insert(k0,t);}let t=&s.tab[&k0];for v in 0..nt{if t[c.map(&g,v)]<own&&!has(&km,v){put(&mut km,v);s.why[v]=('L',u);}}}}
  // distinct sub-multisets of size z; at a non-root the newest type is taken with its full multiplicity (smaller ones were tested before)
  let mut pos:Vec<Vec<usize>>=vec![];for j in (0..l).rev(){if let Some(p)=pos.iter_mut().find(|p|h[p[0]]==h[j]){p.push(j);}else{pos.push(vec![j]);}}
  for z in [4usize,6,8,10,12,14,16]{if z>l||z>s.zmax{continue;} let mut subs:Vec<(u64,[i32;9])>=vec![];
   {fn rec(pos:&Vec<Vec<usize>>,h:&[u8],cv:&Vec<[i32;9]>,i:usize,z:usize,u:u64,x:[i32;9],rem:usize,fresh:bool,k:usize,o:&mut Vec<(u64,[i32;9])>){if z==0{if (i>0)&&x[0].abs()<=2&&x[1..=k].iter().all(|y|y.abs()<=2){o.push((u,x));}return;}if i==pos.len()||z>rem{return;}let p=&pos[i];let v=&cv[h[p[0]] as usize];
     for t in 0..=p.len().min(z){if i==0&&!fresh&&t<p.len(){continue;}let mut y=x;for e in 0..9{y[e]+=t as i32*v[e];}let mut w=u;for q in 0..t{w|=1<<p[q];}rec(pos,h,cv,i+1,z-t,w,y,rem-p.len(),fresh,k,o);}}
    rec(&pos,h,&cv,0,z,0,[0;9],l,fresh,k,&mut subs);}
   let mut fresh_tests=0; for (u,x) in subs{for v in 0..nt{if has(&km,v){continue;}let mut y=x;let mut ok=true;for i in 0..9{y[i]+=c.vec[v][i];ok&=y[i].abs()<=1;}if !ok||c.typ(&y).is_none(){continue;}
     let mut q=sub(u);q.push(v as u8);let key=c.canon(&q).0;let r=if let Some(&r)=s.status.get(&key){r}else{if z>=8{if fresh_tests>=if l>=s.lz{s.ftmax}else{s.fts}{continue;}fresh_tests+=1;}let r=c.direct(&unkey(key),true,false);s.reps+=(r>0) as usize;s.status.insert(key,r);r};if r==2{put(&mut km,v);s.why[v]=('R',u);}}}}
  let alive0=(0..nt).any(|v|!has(&km,v));if !alive0{let mut f=sh;f[0]*=2;s.lf=f;return Some(vec![]);}
  if s.two&&l>=s.l2{let mut cs=combos(6);let cl=cs.len();for i in 0..cl{let j=i+(s.rnd()%(cl-i) as u64) as usize;cs.swap(i,j);let u=cs[i];if sumu(u).iter().any(|x|x.abs()>2){continue;}let key=c.canon(&sub(u)).0;let r=if let Some(&r)=s.six.get(&key){r}else{if s.nnew>=60{continue;}s.nnew+=1;let y=Instant::now();let r=c.direct(&unkey(key),true,true)==3;s.tsix+=y.elapsed().as_secs_f64();s.nsix+=1;s.six.insert(key,r);r};if r{s.nnew=0;s.cut2+=1;return None;}}s.nnew=0;}
  let alive:Vec<usize>=(0..nt).filter(|&v|!has(&km,v)).collect();if alive.is_empty(){return Some(vec![]);}
  let ns:Vec<f64>=(0..nt).map(|v|{let x:i32=(0..9).map(|i|(sh[i]+c.vec[v][i]).pow(2)*(1+(i==0) as i32)).sum();s.base.powf((x-8) as f64/4.0).min(1e200)}).collect();
  let cost=|f:&[i32;9]|->f64{let d:i32=(0..9).map(|i|f[i]*sh[i]).sum();if d<=0{return f64::MAX;}let mut q=0f64;for &v in &alive{let d:i32=(0..9).map(|i|f[i]*c.vec[v][i]).sum();if d<0{q+=ns[v];}}q};
  let mut b=(f64::MAX,[0i32;9]);{let mut t=|f:[i32;9]|{let q=cost(&f);if q<b.0{b=(q,f);}};let mut f=sh;f[0]*=2;t(f);for sg in [1,-1]{for i in 0..=k{let mut f=[0;9];f[i]=sg;t(f);for j in 1..=k{let mut f=[0;9];f[i]+=sg;f[j]-=1;t(f);}}}}
  for _ in 0..200{if b.0==0.0{break;}let mut f=b.1;for _ in 0..1+s.rnd()%2{let i=(s.rnd()%(k as u64+1)) as usize;f[i]+=if s.rnd()&1==0{1}else{-1};}let q=cost(&f);if q<=b.0{b=(q,f);}}
  assert!(b.0<f64::MAX);let f=b.1;s.lf=f;// sound merging: swaps of two rows that agree on all of h and preserve the excluded set km
  let mut gens:Vec<Vec<u8>>=vec![];let pat=|i:usize|h.iter().fold(0u64,|a,&q|a*2+(c.b[q as usize]>>i&1) as u64);
  for i in 0..k{for j in i+1..k{if pat(i)!=pat(j){continue;}let t:Vec<u8>=(0..nt).map(|v|{let b=c.b[v];let d=(b>>i^b>>j)&1;c.id[(c.st[v]+1) as usize][(b^(d<<i|d<<j)) as usize]}).collect();if (0..nt).all(|v|has(ex0,v)==has(ex0,t[v] as usize)){gens.push(t);}}}
  let mut ks:Vec<(f64,usize)>=vec![];for &v in &alive{if (0..9).map(|i|f[i]*c.vec[v][i]).sum::<i32>()<0{ks.push((if s.ord=="u"{ns[v]}else{-ns[v]},v));}}
  ks.sort_by(|x,y|x.partial_cmp(y).unwrap());let mut out=vec![];let mut ex=*ex0;for (_,v) in ks{if has(&km,v){continue;}out.push((v as u8,km,ex));put(&mut km,v);put(&mut ex,v);let mut st=vec![v];while let Some(x)=st.pop(){for g in &gens{let y=g[x] as usize;if !has(&ex,y){put(&mut km,y);put(&mut ex,y);st.push(y);}}}}
  Some(out)}
 let mut s=S{status:HM::default(),six:HM::default(),tab:HM::default(),rank:HM::default(),base,two,ord,nsix:0,tsix:0.0,rng:seed*0x9E3779B97F4A7C15+1,cut2:0,reps:0,closed:0,l2:std::env::var("L2").map_or(12,|x|x.parse().unwrap()),lmax:std::env::var("LMAX").map_or(99,|x|x.parse().unwrap()),nlong:0,fts:std::env::var("FTS").map_or(0,|x|x.parse().unwrap()),lz:std::env::var("LZ").map_or(14,|x|x.parse().unwrap()),ftmax:std::env::var("FT").map_or(40,|x|x.parse().unwrap()),zmax:std::env::var("ZMAX").map_or(12,|x|x.parse().unwrap()),nnew:0,lf:[0;9],why:vec![(' ',0);nt]};
 // roots: breadth-first to 4 columns with merging, no sibling exclusion
 let mut lv:std::collections::BTreeSet<Key>=(0..nt).map(|v|c.canon(&[v as u8]).0).collect();s.rng=0x9E3779B97F4A7C15;
 for _ in 1..4{let mut nx:std::collections::BTreeSet<Key>=Default::default();for q in &lv{for x in node(&mut c,&mut s,&unkey(*q),&[0;4],&[0;4],u32::MAX,true).unwrap(){let mut y=unkey(*q);y.push(x.0);nx.insert(c.canon(&y).0);}}lv=nx;}
 let mut o:Vec<(usize,Key)>=lv.iter().map(|q|(node(&mut c,&mut s,&unkey(*q),&[0;4],&[0;4],u32::MAX,true).unwrap().len(),*q)).collect();o.sort();for(i,x) in o.iter().enumerate(){s.rank.insert(x.1,i as u32);}
 println!("roots: {}",o.len()); s.rng=seed*0x9E3779B97F4A7C15+1;
 /*struct N{h:Vec<u8>,km:M,ex:M,own:u32}*/
 struct N{h:Vec<u8>,km:M,ex:M,own:u32,why:std::rc::Rc<Vec<(char,u64)>>}
 let pick:Vec<usize>=std::env::var("ROOTS").map_or((0..o.len()).collect(),|x|x.split(',').map(|y|y.parse().unwrap()).collect());

 if mode=="cert"{ // text certificate: a[11] = output file
  use std::io::Write;let mut out=std::io::BufWriter::new(std::fs::File::create(&a[11]).unwrap());let tn=|c:&C,v:usize|format!("{}{}",["Q","0","P"][(c.st[v]+1) as usize],(0..k).map(|i|if c.b[v]>>i&1==1{'+'}else{'-'}).collect::<String>());
  let js=|x:Vec<String>|format!("[{}]",x.join(","));let mut used:HM<Key,()>=HM::default();let mut shut:HM<Key,()>=HM::default();let t1=Instant::now();
  let q=|x:String|format!("\"{}\"",x);
  // reason why v need not be a child of h: Z zero-sum proper subset, F full array solved, R replaceable subset, L lower root
  let reason=|c:&mut C,s:&mut S,h:&[u8],v:usize,own:u32,used:&mut HM<Key,()>,shut:&mut HM<Key,()>|->String{let l=h.len();let cv=c.vec[v];let mut best=String::new();
   'o: for z in [1usize,3,4,5,6,7,8,9,10,2].iter().cloned().chain(11..l+1){if z>l{continue;}let mut x:u64=(1<<z)-1;while x<1<<l{let g:Vec<u8>=(0..l).filter(|j|x>>j&1==1).map(|j|h[j]).collect();let y=c.sum(&g);let mut g2=g.clone();g2.push(v as u8);
     if (0..9).all(|i|y[i]+cv[i]==0){if z<l{best=format!("\"Z{}\"",x);}else{let key=c.canon(&g2).0;shut.insert(key,());best="\"F\"".into();}break 'o;}
     if z==3&&own<u32::MAX&&s.rank.get(&c.canon(&g2).0).map_or(false,|&r|r<own){best=format!("\"L{}\"",x);break 'o;}
     if z==4||z==6||z==8{let mut w=y;for i in 0..9{w[i]+=cv[i];}if c.typ(&w).is_some(){let key=c.canon(&g2).0;let r=if let Some(&r)=s.status.get(&key){r}else{let r=c.direct(&unkey(key),true,false);s.status.insert(key,r);r};if r==2{used.insert(key,());best=format!("\"R{}\"",x);break 'o;}}}
     let lo=x&x.wrapping_neg();let r=x+lo;x=(((r^x)>>2)/lo)|r;}} assert!(!best.is_empty(),"no reason");best};
  // top part, with merging
  let mut lv:std::collections::BTreeSet<Key>=(0..nt).map(|v|c.canon(&[v as u8]).0).collect();s.rng=0x9E3779B97F4A7C15;
  for z in 1..4{let mut nx:std::collections::BTreeSet<Key>=Default::default();let _=z;for qk in &lv{let h=unkey(*qk);let ks=node(&mut c,&mut s,&h,&[0;4],&[0;4],u32::MAX,true).unwrap();let f=s.lf;let mut ch=[0u64;4];for x in &ks{let mut y=h.clone();y.push(x.0);nx.insert(c.canon(&y).0);put(&mut ch,x.0 as usize);}
     let mut rs=vec![];for v in 0..nt{if (0..9).map(|i|f[i]*c.vec[v][i]).sum::<i32>()<0{let mut y=h.clone();y.push(v as u8);if nx.contains(&c.canon(&y).0){continue;}rs.push(format!("{}:{}",q(tn(&c,v)),reason(&mut c,&mut s,&h,v,u32::MAX,&mut used,&mut shut)));}}
     writeln!(out,"{{\"top\":{},\"f\":{:?},\"why\":{{{}}}}}",js(h.iter().map(|&x|q(tn(&c,x as usize))).collect()),&f[..=k],rs.join(",")).unwrap();}lv=nx;}
  for(i,x) in o.iter().enumerate(){writeln!(out,"{{\"root\":{},\"h\":{}}}",i,js(unkey(x.1).iter().map(|&x|q(tn(&c,x as usize))).collect())).unwrap();}
  let mut nn=0usize;for &i in &pick{let mut st=vec![N{h:unkey(o[i].1),km:[0;4],ex:[0;4],own:i as u32,why:std::rc::Rc::new(vec![(' ',0);nt])}];
   while let Some(x)=st.pop(){nn+=1;s.why=(*x.why).clone();let ks=node(&mut c,&mut s,&x.h,&x.km,&x.ex,x.own,x.h.len()==4).unwrap();let wy=std::rc::Rc::new(s.why.clone());let f=s.lf;let kidv:Vec<u8>=ks.iter().map(|y|y.0).collect();let mut exl=x.ex;
     // recompute final exclusion set after all children (children and their swap images)
     let pat=|i:usize|x.h.iter().fold(0u64,|a,&q|a*2+(c.b[q as usize]>>i&1) as u64);let mut gens:Vec<Vec<u8>>=vec![];for i in 0..k{for j in i+1..k{if pat(i)!=pat(j){continue;}let t:Vec<u8>=(0..nt).map(|v|{let b=c.b[v];let d=(b>>i^b>>j)&1;c.id[(c.st[v]+1) as usize][(b^(d<<i|d<<j)) as usize]}).collect();if (0..nt).all(|v|has(&x.ex,v)==has(&x.ex,t[v] as usize)){gens.push(t);}}}
     for &v in &kidv{let mut sk=vec![v];put(&mut exl,v as usize);while let Some(z)=sk.pop(){for g in &gens{let y=g[z as usize];if !has(&exl,y as usize){put(&mut exl,y as usize);sk.push(y);}}}}
     let mut rs=vec![];for v in 0..nt{if (0..9).map(|i|f[i]*c.vec[v][i]).sum::<i32>()<0&&!has(&exl,v){rs.push(format!("{}:{}",q(tn(&c,v)),{let (t,m)=wy[v];let l=x.h.len();let mut g:Vec<u8>=(0..l).filter(|j|m>>j&1==1).map(|j|x.h[j]).collect();g.push(v as u8);match t{'Z' if m==(1u64<<l)-1=>{shut.insert(c.canon(&g).0,());"\"F\"".to_string()},'R'=>{used.insert(c.canon(&g).0,());format!("\"R{}\"",m)},'Z'|'L'=>format!("\"{}{}\"",t,m),_=>panic!("no reason")}}));}}
     writeln!(out,"{{\"n\":{},\"new\":{},\"f\":{:?},\"kids\":{},\"why\":{{{}}}}}",x.h.len(),q(tn(&c,*x.h.last().unwrap() as usize)),&f[..=k],js(kidv.iter().map(|&y|q(tn(&c,y as usize))).collect()),rs.join(",")).unwrap();
     for (v,m0,e0) in ks.into_iter().rev(){let mut h=x.h.clone();h.push(v);st.push(N{h,km:m0,ex:e0,own:x.own,why:wy.clone()});}} writeln!(out,"{{\"done\":{}}}",i).unwrap();}
  // witnesses: a net is written as the +row -> -row edges inside W; choices index the lexicographically sorted distinct nets, so write edges explicitly
  let mut ei2=vec![];for i in 0..k{for j in i+1..k{ei2.push((i,j));}}let en=|x:&Net|->String{let mut z=vec![];for(e,&(i,j)) in ei2.iter().enumerate(){if x[e]>0{z.push(format!("{}{}",i,j));}else if x[e]<0{z.push(format!("{}{}",j,i));}}format!("\"{}\"",z.join(" "))};
  let mut rs=991u64;let mut wit=|c:&mut C,t:&Net,h:&Vec<u8>|->String{for _ in 0..100000{if c.local(t,h,3000,&mut rs){let l=c.lc.clone();return js((0..h.len()).map(|j|en(&c.nets[h[j] as usize][l[j]])).collect());}}panic!("no witness {:?}",h)};
  let (nu,nf)=(used.len(),shut.len());
  for key in shut.keys(){let h=unkey(*key);let w=wit(&mut c,&[0;32],&h);writeln!(out,"{{\"solved\":{},\"w\":{}}}",js(h.iter().map(|&x|q(tn(&c,x as usize))).collect()),w).unwrap();}
  for key in used.keys(){let h=unkey(*key);let t=c.typ(&c.sum(&h)).unwrap();let ns=c.nets[t].clone();let mut ws=vec![];for x in &ns{let w=wit(&mut c,x,&h);ws.push(format!("{}:{}",en(x),w));}writeln!(out,"{{\"replace\":{},\"by\":{},\"w\":{{{}}}}}",js(h.iter().map(|&x|q(tn(&c,x as usize))).collect()),q(tn(&c,t)),ws.join(",")).unwrap();}
  println!("certificate: {} roots, {} nodes, {} replaceable sets, {} solved arrays, {:.1}s",pick.len(),nn,nu,nf,t1.elapsed().as_secs_f64());return;}

 if mode=="sub"{ // every sub-multiset of the given set: which are replaceable by 1 or 2 columns? a[11] like 2xP--++---+,...
  let mut ts:Vec<(u8,usize)>=vec![];for w in a[11].split(','){let (n,t)=w.split_once('x').unwrap();let v=(0..nt).find(|&v|format!("{}{}",["Q","0","P"][(c.st[v]+1) as usize],(0..k).map(|i|if c.b[v]>>i&1==1{'+'}else{'-'}).collect::<String>())==t).unwrap();ts.push((v as u8,n.parse().unwrap()));}
  let mut rs=4242u64;let mut res:std::collections::BTreeMap<(usize,usize),(usize,usize)>=Default::default();let mut cnt=vec![0usize;ts.len()];let t1=Instant::now();let mut shown=0;let mut zero=0;
  loop{let mut i=0;while i<ts.len(){cnt[i]+=1;if cnt[i]<=ts[i].1{break;}cnt[i]=0;i+=1;}if i==ts.len()||t1.elapsed().as_secs_f64()>tl{if i<ts.len(){println!("time");}break;}
   let g:Vec<u8>=ts.iter().zip(&cnt).flat_map(|(t,&n)|std::iter::repeat(t.0).take(n)).collect();let n=g.len();if n<5||n>29{continue;}let x=c.sum(&g);if x.iter().all(|y|*y==0){zero+=1;continue;}if x.iter().any(|y|y.abs()>2){continue;}
   let mut cand:Vec<Vec<usize>>=vec![];if n%2==1{if let Some(t)=c.typ(&x){cand.push(vec![t]);}}else{for w in 0..nt{let mut d=x;for i in 0..9{d[i]-=c.vec[w][i];}if let Some(u)=c.typ(&d){if u>=w{cand.push(vec![w,u]);}}}}
   if cand.is_empty(){continue;}let sp=c.supsum(&g);let e=res.entry((n,2-n%2)).or_default();e.0+=1;let mut good=false;
   'c: for w in &cand{let mut sq=vec![0i16;512];for &t in w{for i in 0..512{sq[i]+=c.sup[t][i];}}if (0..512).any(|i|sq[i]>sp[i]){continue;}
     let ns:Vec<Net>=if w.len()==1{c.nets[w[0]].clone()}else{let mut o=vec![];for p in &c.nets[w[0]]{for q in &c.nets[w[1]]{let mut r=*p;for e in 0..32{r[e]+=q[e];}o.push(r);}}o.sort();o.dedup();o};
     for t in &ns{if !(c.local(t,&g,2000,&mut rs)||c.local(t,&g,6000,&mut rs)){continue 'c;}}good=true;break;}
   if good{e.1+=1;if shown<4{shown+=1;println!("  replaceable: size {} counts {:?}",n,cnt);}}}
  println!("zero-sum subsets {}; (size, by) -> (eligible, replaceable): {:?} {:.0}s",zero,res,t1.elapsed().as_secs_f64());return;}
 if mode=="root"{for &i in &pick{let mut st=vec![N{h:unkey(o[i].1),km:[0;4],ex:[0;4],own:i as u32,why:std::rc::Rc::new(vec![(' ',0);nt])}];let mut cnt=[0usize;70];let t1=Instant::now();
  while let Some(x)=st.pop(){if t1.elapsed().as_secs_f64()>tl{println!("root {}: TIME after {} sets {:?}, stack {}",i,cnt.iter().sum::<usize>(),cnt,st.len());return;}let l=x.h.len();cnt[l]+=1;s.why=(*x.why).clone();let nd=node(&mut c,&mut s,&x.h,&x.km,&x.ex,x.own,l==4);let wy=std::rc::Rc::new(s.why.clone());if let Some(ks)=nd{for (v,m0,e0) in ks.into_iter().rev(){let mut h=x.h.clone();h.push(v);st.push(N{h,km:m0,ex:e0,own:x.own,why:wy.clone()});}}}
  println!("root {} EXCLUDED: {} sets, by size {:?}, {:.1}s; closed arrays solved {}, distinct replaceable sets {}, rule-2 cuts {}",i,cnt.iter().sum::<usize>(),cnt.iter().skip(4).take_while(|x|**x>0).collect::<Vec<_>>(),t1.elapsed().as_secs_f64(),s.closed,s.reps,s.cut2);}return;}
 // population estimate over all roots
 let mut pop:Vec<N>=pick.iter().map(|&i|N{h:unkey(o[i].1),km:[0;4],ex:[0;4],own:i as u32,why:std::rc::Rc::new(vec![(' ',0);nt])}).collect();let mut est=pop.len() as f64;let mut total=0.0;let mut cpu=0.0;
 for n in 4..=ml{let t1=Instant::now();let mut kids:Vec<N>=vec![];let(mut used,mut dead,mut cut)=(0usize,0usize,0usize);let (mut sq,mut sk)=(0f64,0f64);
  for i in 0..pop.len(){if t1.elapsed().as_secs_f64()>tl{break;}let j=i+(s.rnd()%(pop.len()-i) as u64) as usize;pop.swap(i,j);used+=1;let x=&pop[i];s.why=(*x.why).clone();let nd=node(&mut c,&mut s,&x.h,&x.km,&x.ex,x.own,n==4);let wy=std::rc::Rc::new(s.why.clone());match nd{None=>cut+=1,Some(ks)=>{if ks.is_empty(){dead+=1;}sk+=ks.len() as f64;sq+=(ks.len()*ks.len()) as f64;for (v,m0,e0) in ks{let mut h=x.h.clone();h.push(v);kids.push(N{h,km:m0,ex:e0,own:x.own,why:wy.clone()});}}}}
  let u=used as f64;let mean=sk/u;let se=((sq/u-mean*mean).max(0.0)/u).sqrt()/mean.max(1e-9);let ms=t1.elapsed().as_secs_f64()/u;total+=est;cpu+=est*ms;
  println!("size {}: est {:.3e} (sampled {}/{}), cut by 6->2 {:.3}, dead {:.3}, children {:.3} +-{:.0}%, {:.2} ms/set",n,est,used,pop.len(),cut as f64/u,dead as f64/u,mean,100.0*se,ms*1e3);
  if std::env::var("SHOW").map_or(false,|x|x==n.to_string()){for x in pop.iter().take(12){let mut m:std::collections::BTreeMap<u8,usize>=Default::default();for q in &x.h{*m.entry(*q).or_default()+=1;}println!("  root {} distinct {} sum {:?} : {}",x.own,m.len(),c.sum(&x.h),m.iter().map(|(q,n)|format!("{}x{}{}",n,["Q","0","P"][(c.st[*q as usize]+1) as usize],(0..k).map(|i|if c.b[*q as usize]>>i&1==1{'+'}else{'-'}).collect::<String>())).collect::<Vec<_>>().join(" "));}}
  if kids.is_empty(){println!("no children left");break;}est*=mean;for i in 0..m.min(kids.len()){let j=i+(s.rnd()%(kids.len()-i) as u64) as usize;kids.swap(i,j);}kids.truncate(m);pop=kids;if s.status.len()>3000000{s.status.clear();}{use std::io::Write;std::io::stdout().flush().ok();}}
 println!("TOTAL est {:.3e} sets, {:.2} core-hours; six-tests {} avg {:.1} ms; {:.0}s",total,cpu/3600.0,s.nsix,1e3*s.tsix/s.nsix.max(1) as f64,t0.elapsed().as_secs_f64());
}
