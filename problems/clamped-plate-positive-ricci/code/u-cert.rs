// Job U: interval certificate for G2 > 0 (fractions <= 1/2), ALL real n >= n0 at once. Outward rounding, mean-value form, bisection. Notation and proof: roundU-notes.md.
// Claim per state (n,K,xi,R1,R2): H*(lam) <= 4 xi^2 w G2/K^2 is concave in lam = lt J/K, and H* > 0 at one valid lower bound of lam and at the upper end 2a = beta.
// sg = scale, p0 = sg*pp, 1-xi = sg*dd; v = r(K-n)/(K+n), r = R2/R1; u = J^2/(4K); nu = 1/(n+2) = sg*nus; f = nus/(nus+u); h = nus/u; k = n/K = sg*ks; Df = (1-f)+f sg k0 xi.
// p0 = sg(a+b): 2nu/(1+2nu) = sg*a, k/(1-k) = sg*b*(1-4nu^2).
// charts (five variables each), K>=2n+2:  XA (sg,a,dd,v,f), XB (sg,h,dd,v,u): sg=p0, a+b=1, dd<=1.   ZA (sg,a,b,v,f), ZB (sg,h,b,v,u): sg=1-xi, a+b<=1.   K<=2n+2: WA (nu,k,dd,v,f), WB (h,k,dd,v,u): sg=1, F1 with p0 -> 1.
//   A: f>=1/4 and xi>=X0.  B: h<=1/3 (f<=1/4).  Small xi, sg=1: SC,SD (K>=2n+2), VC,VD (K<=2n+2): C (nu,k,xi,v,T): 1-f = xi^2 T^2, T<=1.  D (nu,k,e,v,m): 1-f = m^2, xi = e m, e<=1, m<=.9 (f here is >= 1/4.75).
// build: rustc -O -C target-cpu=native -o u-cert.exe u-cert.rs
// usage: u-cert CHART n0 seconds budget [i lo hi]... [drop=l1,l3,g,br]    budget = boxes allowed per starting box; threads = env TH (default 2)
//        u-cert eval CHART n0 : point mode, lines 'v0..v4 L' on stdin (u-check.py); with 'lo hi' five times and L it prints the proved lower bounds over the box (u-box.py)
use std::ops::*; use std::sync::{Mutex,atomic::{AtomicUsize,Ordering::SeqCst}}; use std::time::Instant;
const E:f64=2.220446049250313e-16; const TI:f64=1e-300; const INF:f64=f64::INFINITY; const ND:usize=5;
#[inline(always)] fn dn(a:f64)->f64{ if a.is_finite(){a-a.abs()*E-TI}else if a==INF{1.7e308}else{-INF} }
#[inline(always)] fn up(a:f64)->f64{ if a.is_finite(){a+a.abs()*E+TI}else if a==-INF{-1.7e308}else{INF} }
#[derive(Clone,Copy,Debug)] struct I{a:f64,b:f64}
#[inline(always)] fn p(x:f64)->I{I{a:x,b:x}}
#[inline(always)] fn z(x:f64)->f64{if x.is_nan(){0.}else{x}}
impl I{
 #[inline(always)] fn add(self,o:I)->I{let s=self;I{a:dn(s.a+o.a),b:up(s.b+o.b)}}
 #[inline(always)] fn mul(self,o:I)->I{let s=self;let (q,r,t,u)=(z(s.a*o.a),z(s.a*o.b),z(s.b*o.a),z(s.b*o.b));I{a:dn(q.min(r).min(t.min(u))),b:up(q.max(r).max(t.max(u)))}}
 #[inline(always)] fn neg(self)->I{let s=self;I{a:-s.b,b:-s.a}}
 fn inv(self)->I{let s=self; if s.a<=0.&&s.b>=0.{I{a:if s.a==0.{dn(1./s.b)}else{-INF},b:if s.b==0.{up(1./s.a)}else{INF}}}else{I{a:dn(1./s.b),b:up(1./s.a)}} }
 fn sq(self)->I{let s=self;let m=if s.a<=0.&&s.b>=0.{0.}else{s.a.abs().min(s.b.abs())};let w=s.a.abs().max(s.b.abs());I{a:dn(m*m).max(0.),b:up(w*w)}}
 fn sqrt(self)->I{let s=self;I{a:dn(s.a.max(0.).sqrt()).max(0.),b:up(s.b.max(0.).sqrt())}}
 fn zero(self)->bool{let s=self;s.a==0.&&s.b==0.}
}
#[derive(Clone,Copy)] struct D{v:I,m:I,d:[I;ND]}      // v: over the box, m: at the midpoint, d: partial derivatives over the box
const Z0:I=I{a:0.,b:0.};
#[inline(always)] fn ad(x:I,y:I)->I{if x.zero(){y}else if y.zero(){x}else{x.add(y)}}
#[inline(always)] fn ml(x:I,y:I)->I{if x.zero(){x}else{x.mul(y)}}
impl D{ fn sc(self,k:I)->[I;ND]{let s=self;let mut e=s.d;for x in e.iter_mut(){*x=ml(*x,k)}e}
 fn sq(self)->D{let s=self;D{v:s.v.sq(),m:s.m.sq(),d:s.sc(s.v.mul(p(2.)))}}
 fn inv(self)->D{let s=self;let r=s.v.inv();D{v:r,m:s.m.inv(),d:s.sc(r.sq().neg())}}
 fn sqrt(self)->D{let s=self;let r=s.v.sqrt();D{v:r,m:s.m.sqrt(),d:s.sc(r.mul(p(2.)).inv())}} }
fn k(x:f64)->D{D{v:p(x),m:p(x),d:[Z0;ND]}}
impl Add for D{type Output=D;#[inline]fn add(self,o:D)->D{let s=self;let mut d=s.d;for i in 0..ND{d[i]=ad(d[i],o.d[i])}D{v:s.v.add(o.v),m:s.m.add(o.m),d}}}
impl Neg for D{type Output=D;#[inline]fn neg(self)->D{let s=self;let mut d=s.d;for x in d.iter_mut(){*x=x.neg()}D{v:s.v.neg(),m:s.m.neg(),d}}}
impl Sub for D{type Output=D;#[inline]fn sub(self,o:D)->D{let s=self;s+(-o)}}
impl Mul for D{type Output=D;#[inline]fn mul(self,o:D)->D{let s=self;let mut d=[Z0;ND];for i in 0..ND{d[i]=ad(ml(s.d[i],o.v),ml(o.d[i],s.v))}D{v:s.v.mul(o.v),m:s.m.mul(o.m),d}}}
impl Div for D{type Output=D;fn div(self,o:D)->D{let s=self;s*o.inv()}}
impl Add<f64> for D{type Output=D;fn add(self,o:f64)->D{let s=self;D{v:s.v.add(p(o)),m:s.m.add(p(o)),d:s.d}}}
impl Sub<f64> for D{type Output=D;fn sub(self,o:f64)->D{let s=self;s+(-o)}}
impl Mul<f64> for D{type Output=D;fn mul(self,o:f64)->D{let s=self;D{v:s.v.mul(p(o)),m:s.m.mul(p(o)),d:s.sc(p(o))}}}
impl Add<D> for f64{type Output=D;fn add(self,o:D)->D{let s=self;o+s}}
impl Sub<D> for f64{type Output=D;fn sub(self,o:D)->D{let s=self;(-o)+s}}
impl Mul<D> for f64{type Output=D;fn mul(self,o:D)->D{let s=self;o*s}}
struct S{w:u8,sub:u8,a:bool,nu:f64,pm:f64,dr:[bool;4]}       // chart letter, A or B, bound of nu, bound of p0 T, dropped candidates l1,l3,g,br
struct Bs{sg:D,dd:D,pp:D,nu:D,nus:D,k:D,ks:D,de:D,xi:D,one2:D,io:D,q:D,r:D,den:D,s:D,us:D,cb:D,u:D,f:D,v:D,kap:D,a:D,b:D,df:D,lx:D,dg:D,ap:D}   // df,lx: Df and its partner xi, dg,ap: slope of g and A1 slope, all divided by a common positive factor
const X0:f64=0.2;                                     // charts S,V: xi<=X0 (and f>=1/4); the A charts then need xi>=X0 only
fn base(x:&[D;ND],c:&S)->Bs{ let one=k(1.); let (y0,y1,zz,v,y4)=(x[0],x[1],x[2],x[3],x[4]); let small=c.w==b'S'||c.w==b'V';
 let (sg,dd,pp,nu,nus,kk,ks,a,b,u,f);
 if small{ nu=y0;kk=y1;sg=one;nus=nu;ks=kk;a=one;b=one; let xi=if c.sub==b'C'{zz}else{zz*y4}; dd=1.-xi; f=if c.sub==b'C'{1.-xi.sq()*y4.sq()}else{1.-y4.sq()}; u=if c.sub==b'C'{nu*xi.sq()*y4.sq()/f}else{nu*y4.sq()/f};
  pp=if c.w==b'V'{one}else{nu*2./(1.+nu*2.)+kk/(1.-kk)/((1.-nu*2.)*(1.+nu*2.))}; }
 else if c.w==b'W'{ kk=y1;dd=zz;sg=one;pp=one; if c.a{nu=y0;f=y4;u=nu*(1.-f)/f}else{u=y4;nu=u*y0;f=y0/(1.+y0)} nus=nu;ks=kk;a=one;b=one; }
 else{ sg=y0; if c.a{a=y1;f=y4;nus=a/((1.-sg*a)*2.);u=nus*(1.-f)/f}else{u=y4;f=y1/(1.+y1);nus=u*y1;a=nus*2./(1.+nus*sg*2.)}
  if c.w==b'X'{dd=zz;pp=one;b=1.-a}else{dd=one;b=zz;pp=a+b} nu=sg*nus;let t=b*(1.-nu*2.)*(1.+nu*2.);ks=t/(1.+sg*t);kk=sg*ks; }
 let p0=if c.w==b'W'{one}else{sg*pp}; let de=sg*dd;let xi=if small{if c.sub==b'C'{zz}else{zz*y4}}else{1.-de};let one2=1.-nu*2.;let r=v*(1.+kk)/(1.-kk);let den=(1.+xi)+de*r;let s=((1.+xi)-de*r)/den;let us=u*s;
 let q=xi.sq();let io=one2.inv(); let k0=(1.+xi*kk*nu*io)*one2/(one2.sq()-nu.sq())*0.5; let (df,lx,dg,ap);
 if small&&c.sub==b'C'{ df=xi*y4.sq()+f*k0;lx=one;dg=y4.sq()+f*io*(kk-xi);ap=f*io*2.*(xi*nu*y4.sq()*s/f+xi-kk)/dg; }
 else if small{ df=y4+f*k0*zz;lx=zz;dg=1.+f*zz.sq()*io*(kk-xi);ap=f*io*2.*(xi*nu*s/f+zz.sq()*(xi-kk))/dg; }
 else{ df=(1.-f)+f*sg*k0*xi;lx=xi;dg=(1.-f)+f*sg*q*io*(kk-xi);ap=xi*io*(us+xi*(xi-kk))*2.*f/dg; }
 Bs{sg,dd,pp,nu,nus,k:kk,ks,de,xi,one2,io,q,r,den,s,us,cb:(1.-kk*xi)*2.+us*2.,u,f,v,kap:1.-p0,a,b,df,lx,dg,ap} }
impl Div<D> for f64{type Output=D;fn div(self,o:D)->D{let s=self;o.inv()*s}}
impl Div<f64> for D{type Output=D;fn div(self,o:f64)->D{let s=self;D{v:s.v.mul(p(o).inv()),m:s.m.mul(p(o).inv()),d:s.sc(p(o).inv())}}}
fn gg(b:&Bs,lam:D,a1:D,cx:D,sc:bool)->D{ let (nu,xi,q,io,s,f,sg)=(b.nu,b.xi,b.q,b.io,b.s,b.f,b.sg); let (ns,ks,ds,l0)=if sc{(b.nus,b.ks,b.dd,lam*sg)}else{(nu,b.k,b.de,lam)};
 let yh=nu*cx;let ys=ns*cx;let mu=q*a1+xi*b.k*(1.-nu)*io*2.;let ka=mu+l0;let rh=q*nu*io;let la=b.u*2.+xi*(a1+yh);let eps=1.-xi*s;
 let df=b.df;
 let bb=xi*ks*(1.-nu)*io*2.+ys-ds*(1.+xi)*a1;
 let rest=bb*(mu-rh*ka)+lam*(a1+mu-yh-rh*ka*2.)+xi*ys*s*(a1*2.-yh*2.-ka*(1.+rh))-la*eps*io*ns*(b.k*2.+xi*ka);
 let lead=if sc{f*0.5}else{f*sg*0.5}; ka*(1.-rh)*(ys*df+b.lx*(a1+yh)*cx*lead)+df*rest }
// same without the positive lead term, divided by Df (for corners where Df -> 0)
fn g0(b:&Bs,lam:D,a1:D,cx:D,sc:bool)->D{ let (nu,xi,q,io,s,sg)=(b.nu,b.xi,b.q,b.io,b.s,b.sg); let (ns,ks,ds,l0)=if sc{(b.nus,b.ks,b.dd,lam*sg)}else{(nu,b.k,b.de,lam)};
 let yh=nu*cx;let ys=ns*cx;let mu=q*a1+xi*b.k*(1.-nu)*io*2.;let ka=mu+l0;let rh=q*nu*io;let la=b.u*2.+xi*(a1+yh);let eps=1.-xi*s;let bb=xi*ks*(1.-nu)*io*2.+ys-ds*(1.+xi)*a1;
 ka*(1.-rh)*ys+bb*(mu-rh*ka)+lam*(a1+mu-yh-rh*ka*2.)+xi*ys*s*(a1*2.-yh*2.-ka*(1.+rh))-la*eps*io*ns*(b.k*2.+xi*ka) }
// xi^2 times gg, qa = xi^2 a1 (small-xi charts, sg=1)
fn gq(b:&Bs,lam:D,qa:D,cx:D)->D{ let (nu,xi,q,io,s)=(b.nu,b.xi,b.q,b.io,b.s); let yh=nu*cx;let ys=yh;let mu=qa+xi*b.k*(1.-nu)*io*2.;let ka=mu+lam;let rh=q*nu*io;let qla=b.u*q*2.+xi*(qa+q*yh);
 let qbb=q*(xi*b.k*(1.-nu)*io*2.+ys)-b.de*(1.+xi)*qa; let rest=qbb*(mu-rh*ka)+lam*(qa+q*(mu-yh-rh*ka*2.))+xi*ys*s*(qa*2.-q*(yh*2.+ka*(1.+rh)))-qla*(1.-xi*s)*io*nu*(b.k*2.+xi*ka);
 ka*(1.-rh)*(q*ys*b.df+b.lx*(qa+q*yh)*cx*b.f*0.5)+b.df*rest }
// H*/sg = mu*g'*c3 + l*co + h*(u*uu + sg*ss) exactly (u-sym2.py): returns (co, uu, ss, c3).
fn h2(b:&Bs,l:D,a1:D,cx:D,h:D)->[D;4]{ let (nu,nus,xi,q,io,s,sg,u,k)=(b.nu,b.nus,b.xi,b.q,b.io,b.s,b.sg,b.u,b.k); let yh=nu*cx;let ys=nus*cx;let mu=q*a1+xi*k*(1.-nu)*io*2.;let ka=mu+l*sg;let rh=q*nu*io;let la=u*2.+xi*(a1+yh);let eps=1.-xi*s;
 let bb=xi*b.ks*(1.-nu)*io*2.+ys-b.dd*(1.+xi)*a1; let k0=(1.+xi*k*nu*io)*b.one2/(b.one2.sq()-nu.sq())*0.5; let e1=xi*k*(3.-nu*4.)*io*2.+cx-4.-b.us*4.; let ee=(1.+h*sg*k0*xi)*2.;
 [a1+mu*nu*2.-yh-rh*ka*2., e1*mu+xi*cx*s*(a1*2.-yh*2.-ka*(1.+rh))-la*eps*io*(k*2.+xi*ka)-sg*q*io*ka*bb+ka*(1.-rh)*cx,
  mu*(xi*cx*(h*(xi*cx-a1*q*k*io)+nus*cx-nus*q*io*(a1+yh)-h*k0*xi*2.)/ee+a1*q*b.ks*io)+l*xi*(1.-rh)*(a1+yh)*cx/ee, 1.-h*sg*xi*cx/ee] }
struct R<'t>{rad:&'t [f64;ND],g:bool,sens:[f64;ND]}
fn nn(x:f64)->f64{if x.is_nan(){-INF}else{x}}
impl<'t> R<'t>{ fn e(&self,x:&D)->([f64;ND],f64){let mut e=[0.;ND];let mut sm=0.;for i in 0..ND{let d=x.d[i];if !d.zero(){e[i]=up(d.a.abs().max(d.b.abs())*self.rad[i]);if e[i].is_nan(){e[i]=INF} sm=up(sm+e[i])}}(e,sm)}
 fn pos(&mut self,x:D,ex:bool,free:bool)->bool{ if !(self.g||free){return false} let (e,sm)=self.e(&x); let l=nn(x.v.a).max(nn(dn(x.m.a-sm))); if l>0.{return true}
  if !ex&&sm.is_finite()&&sm>0.&&x.m.a>0.{let w=(x.m.a/sm).min(1.);for i in 0..ND{self.sens[i]+=e[i]/sm*w}} false } }
fn test(bx:&[[f64;2];ND],c:&S,sens:&mut [f64;ND],lt:Option<f64>)->u8{
 let mut rad=[0.;ND];let mut x=[k(0.);ND]; for i in 0..ND{let (l,h)=(bx[i][0],bx[i][1]);let m=(l+h)/2.;rad[i]=up(h-m).max(up(m-l));let mut d=[Z0;ND];d[i]=p(1.);x[i]=D{v:I{a:l,b:h},m:p(m),d}}
 let b=base(&x,c); let g=b.den.v.a>0.&&b.one2.v.a>0.; let mut r=R{rad:&rad,g,sens:[0.;ND]}; let w=c.w==b'W'||c.w==b'V'; let small=c.w==b'S'||c.w==b'V'; let (nu,kk,xi,q,us,sg,u,f)=(b.nu,b.k,b.xi,b.q,b.us,b.sg,b.u,b.f);
 if r.pos(if w||small{nu-c.nu}else{sg*b.a-c.pm},true,true){return 1}
 let xk=kk*(1.-nu)*2.-b.one2; if r.pos(if w{-xk}else{xk},true,false){return 1}
 if r.pos(b.de*b.r-(1.+xi),true,false)||r.pos(u*b.r.sq()*4.-(1.+kk)*b.den.sq(),true,false){return 1}
 if w&&r.pos(kk.sq()*(1.-nu)*2.-b.one2,true,false){return 1}
 if c.w==b'X'&&r.pos(-b.b,true,true){return 1} if c.w==b'Z'&&r.pos(b.pp-1.,true,true){return 1}
 if (c.a||small)&&r.pos(u-(if w{4.}else{9.}),true,false){return 1}
 if c.sub==b'D'&&r.pos(xi-X0,true,true){return 1} if c.sub==b'A'&&r.pos(X0-xi,true,true){return 1}
 if !g{*sens=r.sens;return 0}
 let ha=1.-kk*xi;let hc=(q*ha+us*2.)*b.io;let hi=b.cb-hc; let one2=b.one2;let io=b.io;
 let aof=|l:D|(one2*ha*2.-nu*us*4.-one2*sg*l)/q;
 let l1=(u*b.pp*4.+b.dd*((1.+kk)*(1.-b.v)*b.den-u*(1.+b.r)*2.))/b.den;
 let ppp=kk*io/(1.+kk)*0.5;let p0=(kk*io/(1.+kk)-nu*2.)/(1.+nu*2.); let l3=|pq:D|u*4.*((1.+xi)*b.pp+b.dd*pq*b.r.sq()-(1.+xi)*b.dd*(1.-b.r.sq())*0.5)/b.den.sq();
 let (la,lb)=(l3(ppp),l3(p0)); let ri=kk*(1.-nu*4.)-nu*4.; let near=r.pos(ri,true,false); let far=r.pos(-ri,true,false);     // near: rho0<n/4
 let dg=b.dg;let gp=!c.dr[2]&&r.pos(dg,true,false); let ap=b.ap;let lg=b.dd*(1.+xi)*2.-b.ks*xi*2.-b.nus*(us+q)*io*4.-q*ap*io;
 let bv=!w&&!c.dr[3]&&r.pos(u*b.kap*4.-(1.-kk)*b.den.sq(),true,false); let br=if bv{b.cb-(b.kap*(1.-kk)*u).sqrt()*4.}else{k(0.)};
 // g0 drops the lead term, which is >= 0 only if kappa'=M'+lam >= 0 (half-note 8.4(i)); l may be negative, so kappa'>0 is tested here (repair after R57)
 let mut gl=|r:&mut R,l:D,a:D|r.pos(gg(&b,l,a,b.cb-l*sg,true),false,false)||(r.pos(g0(&b,l,a,b.cb-l*sg,true),false,false)&&r.pos(one2*ha*2.-nu*us*4.-one2*sg*l+xi*kk*(1.-nu)*io*2.+l*sg,true,false))||(small&&r.pos(gq(&b,l,one2*ha*2.-nu*us*4.-one2*sg*l,b.cb-l*sg),false,false));
 if let Some(y)=lt{ let wide=rad.iter().any(|z|*z>1e-12); let val=|x:D|if wide{let (_,sm)=r.e(&x);nn(x.v.a).max(nn(dn(x.m.a-sm)))}else{(x.v.a+x.v.b)/2.}; let y=k(y); let a=aof(y); let cx=b.cb-y*sg; let hh=if f.v.b<1.{f/(1.-f)}else{k(0.)}; let e=h2(&b,y,a,cx,hh);     // point mode: coordinates, bounds, forms at the true lam/sg
  let o=[nu,kk,xi,u,b.s,b.r,hi/sg,l1,la,lb,lg,2.+sg*ap-aof(lg),br/sg,gg(&b,y,a,cx,true),g0(&b,y,a,cx,true),gq(&b,y,one2*ha*2.-nu*us*4.-one2*sg*y,cx),b.df,e[0],e[1],e[2],e[3],hh,gg(&b,hi,ha,hc,false),g0(&b,hi,ha,hc,false),gg(&b,hi/sg,aof(hi/sg),b.cb-hi,true),b.lx];
  print!("{} {} {}",gp as u8,bv as u8,near as u8);for x in o{print!(" {:e}",val(x))} }
 if !c.dr[0]&&r.pos(l1*sg-hi,true,false){return 1}
 if !c.dr[1]&&(far||r.pos(la*sg-hi,true,false))&&(near||r.pos(lb*sg-hi,true,false)){return 1}
 if gp&&(r.pos(lg*sg-hi,true,false)||r.pos(ha-(2.+sg*ap),true,false)){return 1} if bv&&r.pos(br-hi,true,false){return 1}
 let mut ok=false;
 if r.pos(gg(&b,hi,ha,hc,false),false,false)||r.pos(g0(&b,hi,ha,hc,false),false,false){
  ok=gl(&mut r,k(0.),aof(k(0.)))||(!c.dr[0]&&gl(&mut r,l1,aof(l1)))||(!c.dr[1]&&(far||gl(&mut r,la,aof(la)))&&(near||gl(&mut r,lb,aof(lb))))||(gp&&gl(&mut r,lg,2.+sg*ap));
  if !ok&&gp&&!small&&f.v.b<1.{ let (_,sm)=r.e(&lg);let mut t=lg.v.b;let m=up(lg.m.b+sm);if m<t{t=m} if t.is_finite(){let l0=I{a:0.,b:t.max(0.)};let l=D{v:l0,m:l0,d:[Z0;ND]}; let h=if c.a{f/(1.-f)}else if w{x[0]}else{x[1]};
    let e=h2(&b,l,aof(l),b.cb-l*sg,h); ok=r.pos(e[0],true,false)&&r.pos(e[3],true,false)&&((r.pos(e[1],true,false)&&r.pos(e[2],true,false))||r.pos(u*e[1]+sg*e[2],false,false));} }
  if !ok&&bv{ ok=gl(&mut r,br/sg,aof(br/sg)); for z in [1.,4.,16.]{ if !ok&&r.pos(br-sg*z,true,false){ok=gl(&mut r,k(z),aof(k(z)))} } } }
 *sens=r.sens; if ok{2}else{0} }
fn nth()->usize{std::env::var("TH").ok().and_then(|s|s.parse().ok()).unwrap_or(2)}
fn main(){ let mut a:Vec<String>=std::env::args().skip(1).collect(); let ev=a[0]=="eval"; if ev{a.remove(0);}
 let mut dr=[false;4]; a.retain(|s|if let Some(t)=s.strip_prefix("drop="){for (i,n) in ["l1","l3","g","br"].iter().enumerate(){if t.split(',').any(|y|y==*n){dr[i]=true}}false}else{true});
 let ch=a[0].as_bytes().to_vec(); let v:Vec<f64>=a[1..].iter().map(|s|s.parse().unwrap()).collect(); let n0=v[0];
 let c=S{w:ch[0],sub:ch[1],a:ch[1]==b'A',nu:(1./(n0+2.))*(1.+1e-15),pm:2./(n0+4.)*(1.+1e-15),dr}; let w=c.w==b'W'||c.w==b'V'; let small=c.w==b'S'||c.w==b'V';
 if ev{for l in std::io::stdin().lines(){let v:Vec<f64>=l.unwrap().split_whitespace().map(|s|s.parse().unwrap()).collect();let b=if v.len()==11{[[v[0],v[1]],[v[2],v[3]],[v[4],v[5]],[v[6],v[7]],[v[8],v[9]]]}else{[[v[0];2],[v[1];2],[v[2];2],[v[3];2],[v[4];2]]};let mut s=[0.;ND];let r=test(&b,&c,&mut s,Some(v[v.len()-1]));println!(" code {}",r)}return}
 let (lim,bud)=(v[1],v[2] as usize); let h=1./3.*(1.+1e-9);
 let mut b0=[if w{if c.a{[0.,c.nu]}else{[0.,h]}}else{[0.,1.]},if w{[0.39,0.70711]}else if c.a{[0.,1.]}else{[0.,h]},[0.,1.],[0.,1.],if c.a{[0.25,1.]}else{[0.,if w{4.}else{9.}]}];
 if small{b0=[[0.,c.nu],if w{[0.39,0.70711]}else{[0.,0.5]},if c.sub==b'C'{[0.,X0*(1.+1e-12)]}else{[0.,1.]},[0.,1.],if c.sub==b'C'{[0.,1.]}else{[0.,0.9]}];}
 let full=b0; let mut i=3; while i+2<v.len(){b0[v[i] as usize]=[v[i+1],v[i+2]];i+=3} let wd:Vec<f64>=(0..ND).map(|i|b0[i][1]-b0[i][0]).collect(); let _=full;
 let split=|b:&[[f64;2];ND],s:&[f64;ND]|{let t:f64=s.iter().sum::<f64>().max(1e-9);let mut j=0;let mut m=-1.;for i in 0..ND{let q=(s[i]/t+0.12)*((b[i][1]-b[i][0])/wd[i]).sqrt();if q>m{m=q;j=i}}let c=(b[j][0]+b[j][1])/2.;let mut x=*b;let mut y=*b;x[j][1]=c;y[j][0]=c;(x,y)};
 let t0=Instant::now(); let mut q=std::collections::VecDeque::from([b0]); let mut n1=0usize; while q.len()<20000{match q.pop_front(){None=>break,Some(b)=>{n1+=1;let mut s=[0.;ND];if test(&b,&c,&mut s,None)==0{let (x,y)=split(&b,&s);q.push_back(x);q.push_back(y)}}}}
 let q:Vec<_>=q.into(); let nx=AtomicUsize::new(0); let tot=Mutex::new((n1,0usize,Vec::<(usize,[[f64;2];ND],[[f64;2];ND])>::new(),0usize));
 std::thread::scope(|sc|{for _ in 0..nth(){sc.spawn(||{loop{let i=nx.fetch_add(1,SeqCst);if i>=q.len(){break} if t0.elapsed().as_secs_f64()>lim{tot.lock().unwrap().3+=1;continue}
   let mut st=vec![q[i]];let mut e=0;let mut dp=q[i]; while let Some(b)=st.pop(){ if e>=bud{st.push(b);break} e+=1;let mut s=[0.;ND];if test(&b,&c,&mut s,None)==0{dp=b;let (x,y)=split(&b,&s);st.push(x);st.push(y)}}
   let mut t=tot.lock().unwrap();t.0+=e;t.1=t.1.max(e);if !st.is_empty(){t.2.push((st.len(),q[i],dp))} }});}});
 let t=tot.into_inner().unwrap(); println!("{} n>={} {:?} drop {:?}: start boxes {} evaluated {} largest {} | over budget {} untouched {} {:.0}s {}",a[0],n0,&v[3..],dr,q.len(),t.0,t.1,t.2.len(),t.3,t0.elapsed().as_secs_f64(),if t.2.is_empty()&&t.3==0{"COMPLETE"}else{""});
 let l=t.2.len(); for j in [0,l/3,2*l/3,l.max(1)-1]{if j<l{println!("   over: {:?}\n     deep {:?}",t.2[j].1,t.2[j].2)}} }
