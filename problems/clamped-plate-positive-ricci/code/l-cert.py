"""Job L: interval certificates C1, C2, C3 for the case K>=2n+2, ALL real n>=21 at once (nu=1/N=1/(n+2) in [0,1/23]); roundL-notes.md.
Outward rounding, mean-value form; interval classes I (d-boxes.py) and D (d-box2.py).
C1 (use t<=1/2) and C1b (t>=1/2): a*lt>=5.2.      variables k=n/K, t=2s/(1+2s) with s=K/N^2, Y=(1-xi)/p0<=12, r=R2/R1<=1, u=J^2/(4K)<=9
C2: (1-max(1.05/P,chi))T>=1.05(1+chi) for zeta=xi K/N<=1, J^2<=2.04 zeta N.  variables nu,k,zeta,h=(r-1)/k,g=J^2/(2.04 zeta N)
C3: T>=1.59 for zeta>=1.  variables nu,k,zeta
usage: l-cert.py C1|C1b|C2|C3 seconds [lo hi of variable 2] [scale]     (scale multiplies the target: >1 = harder; used for controls)"""
import sys,time,importlib; sys.dont_write_bytecode=True
import numpy as np
b2=importlib.import_module('d-box2'); bx=b2.bx; I,J,D=bx.I,bx.J,b2.D; np.seterr(all='ignore'); SC=1.0; Q0=J(1.05)/5.2      # interval quotient
def dsqrt(z): r=z.v.sqrt(); return D(r,z.sc(1/(r*2)))
def nuof(k,t):                                                        # nu(1-2nu)=s k, nu<=1/23, s=t/(2(1-t)); increasing in s k; returned as plain interval
    s=t.v/((1-t.v)*2); y=s*k.v; y=I(np.where(np.isnan(y.a),0,y.a),np.where(np.isnan(y.b),np.inf,y.b)); f=lambda y:(1-np.sqrt(np.maximum(1-8*y,0)))/4
    lo=np.maximum(f(np.clip(y.a,0,.125))*(1-1e-12)-1e-15,0); hi=np.minimum(np.where(y.b>=.0398,1,f(np.clip(y.b,0,.125))*(1+1e-12)+1e-15),np.nextafter(1/23,1)); return I(np.minimum(lo,1/23),hi),lo>1/23*(1+1e-9)
def c1(V,nu):
    k,t,Y,r,u=V; F={}
    if nu is None: nu=k; k=nu*(1-nu*2)*(1-t)*2/t                        # chart C1b (t>=1/2): first variable is nu itself
    rc=lambda z:z.inv() if isinstance(z,D) else 1/z
    ie=nu*2+1; eb=rc(ie); one2=1-nu*2; io=rc(one2); den=1-t*k; inv=den.inv()
    p0=(k*io/(1-k)+nu*2)*eb; nup=t*(1-k)*inv*(ie*.5); kp=(1-k)*(1-t)*inv*(one2*ie); tg=(1-t)*inv*ie*nu*(5.2*SC)
    de=Y*p0; xi=1-de; Den=(1+xi)+de*r; k1=1+k*de/(1-k); kap=1-p0; al2=(1+xi-de*r)/Den
    F['neg']=de-1
    F['T1']=k1*(u*4+Y*(((1+k)-(1-k)*r)*Den-u*(1+r)*2))-u*Den*tg*4
    base=(1+xi)*(1-Y*(1-r.sq())*.5); q1=kp/(1+k)*io
    F['T2a']=k1*(base+Y*r.sq()*p0*(q1*.5))-Den.sq()*tg; F['T2b']=k1*(base+Y*r.sq()*p0*((q1-nup*2)*eb))-Den.sq()*tg   # P/p0, P=min of two
    Ca=(1-k)*Den+u*kap*4/Den; Cb=(1-k*xi)*2+u*al2*2; rt=dsqrt(kap*(1-k)*u); Cc=rt*4; Cn=(1-k)*Den*2
    x3=xi.sq()*xi; cmn=(u*al2*2+xi.sq()*(1-k*xi))*io
    for nm,C in (('a',Ca),('b',Cb),('c',Cc),('n',Cn)):
        F['T3'+nm]=k1*(u*((1+xi)*Y-kp*xi)*2-C*nup*(u*2+x3))-u.sq()*tg*4; F['I'+nm]=cmn-C
    F['nbig']=(1-k)*Den.sq()-u*kap*4; F['R2']=u*r.sq()*4-(1+k)*Den.sq()
    return F,{'dom':Den.v.a>0}
def ok1(L):
    A=lambda *n:np.any([L[x]>0 for x in n],axis=0)
    a,c,n=A('T3a','T3b','Ia','Ib'),A('T3c','Ic'),A('T3n','In')          # cot bounds a,b always; c if R1^2>(K-n)/kap; n if R1^2<=(K-n)/kap
    return A('neg','T1','R2')|((L['T2a']>0)&(L['T2b']>0))|((a|n)&(a|c|A('nbig')))
def c2(V,_):
    nu,k,z,h,g=V; F={}; one2=1-nu*2; eb=(1+nu*2).inv(); xi=z*k/one2; de=1-xi; r=1+k*h; Den=(1+xi)+de*r; f=(1-k*xi)*2; j2=z*g*2.04
    x=f*(z*2-de*one2*h)/(Den*2); N2=1                                 # beta X/N
    br=one2*(2-(1-k)*h)*Den*2-j2*(1+r)                                # sign of the Omega bracket in l1, times 2 Den j2
    F['nx']=-x; F['nr']=-r; F['br']=br; F['nxi']=xi-1; F['kbig']=k*2*(1-nu)-one2                # k<=n/(2n+2)=(1-2nu)/(2-2nu)
    ta=f*eb/((1-k)*Den)                                               # beta l1/N without the bracket
    tb=ta+f*de*one2*br/(k*j2*Den*2)                                   # with it
    tf=ta+1; F['cap']=f*de*one2*br-k*j2*Den*2                       # cap>0: the bracket term is >=1
    m2=(1+xi)*de*one2*h*(2+k*h)*.5; pI=(1+xi)*eb/(1-k); 
    tc=f*(pI+de*r.sq()/((1+k)*2)+m2)/Den.sq()
    td=f*(pI+de*r.sq()*eb/(1+k)+m2)/Den.sq(); te=td-f*(1+xi)*eb*nu*one2*h*2/Den.sq()
    chi=nu*2*(1+x*j2*k.sq()/(one2.sq()*f.sq()))                       # c/a <= (2/N)(1+X/beta)
    rhs=(1+chi)*(1.05*SC)
    for nm,tt in (('ta',ta),('tf',tf),('tb',tb),('tc',tc),('td',td),('te',te)):
        T=tt+x; F['A'+nm]=T*(1-Q0)-rhs; F['B'+nm]=T*(1-chi)-rhs; F['C'+nm]=tt*T-nu*T*2.1-rhs*tt; F['t'+nm]=tt    # P=5.2, or P=N tt/2
    F['chi']=-chi+Q0
    return F,{'dom':(Den.v.a>0)}
def ok2(L):
    P=lambda x:(L['t'+x]>0)&(L['B'+x]>0)&((L['A'+x]>0)|(L['C'+x]>0))
    return (L['nx']>0)|(L['nr']>0)|(L['nxi']>0)|(L['kbig']>0)|((L['br']>0)&P('ta'))|((L['cap']>0)&P('tf'))|P('tb')|(P('tc')&P('td')&P('te'))
def c3(V,_):                                                         # region I: P=1/(2q0); region II (k<=4nu/(1-4nu)): closed form
    nu,k,z=V[:3]; one2=1-nu*2; eb=(1+nu*2).inv(); xi=z*k/one2; A=eb/(1-k)+z; B=(1+k).inv()*.5+z; F={}
    F['I']=(1-k*xi)*2*A*B-((1+xi)*B+(1-xi)*A)*(1.59*SC); F['II']=eb*(1-k*xi)*(z+(1+k).inv())-1.59*SC
    F['nxi']=xi-1; F['kbig']=k*2*(1-nu)-one2; F['notII']=k*(1-nu*4)-nu*4
    return F,{'dom':A.v.a>0}
FREE=('neg','nr','nxi','kbig')                                       # exclusions that do not involve 1/Den
ok3=lambda L:(L['nxi']>0)|(L['kbig']>0)|((L['I']>0)&((L['II']>0)|(L['notII']>0)))
def run(kind,lim,rg=None):
    fn,okf={'C1':(c1,ok1),'C1b':(c1,ok1),'C2':(c2,ok2),'C3':(c3,ok3)}[kind]; n1=np.nextafter(1/23,1)
    b0=np.array({'C1':[[0,.5],[0,1],[0,12],[0,1],[0,9]],'C1b':[[0,n1],[.5,1],[0,12],[0,1],[0,9]],'C2':[[0,n1],[0,.5],[0,1],[-8,4.7],[0,1]],'C3':[[0,n1],[0,.5],[1,4]]}[kind],float); d=len(b0)
    if rg: b0[1]=rg
    W=b0[:,1]-b0[:,0]; st=[b0[None]]; ev=lv=0; vol=0; t0=time.time(); tot=np.prod(W)
    while st and time.time()-t0<lim:
        B=st.pop()
        if len(B)>4000: st.append(B[4000:]); B=B[:4000]
        elif len(B)<2000 and st and len(st[-1])<2000: B=np.concatenate([B,st.pop()])
        N=len(B); lo,hi=B[:,:,0],B[:,:,1]; mid=(lo+hi)/2; rad=np.maximum(bx.up(hi-mid),bx.up(mid-lo)); o=I(np.ones(N))
        V=[D(I(lo[:,i],hi[:,i]),[o if j==i else None for j in range(5)]) for i in range(d)]; Vm=[D(I(mid[:,i])) for i in range(d)]
        nu,inf=nuof(V[0],V[1]) if kind=='C1' else (None,np.zeros(N,bool)); F,g=fn(V,nu); G,_=fn(Vm,nu); L={}; sens=np.zeros((N,d))
        for key in F:
            e=np.stack([np.zeros(N) if F[key].d[i] is None else bx.up(np.maximum(abs(F[key].d[i].a),abs(F[key].d[i].b))*rad[:,i]) for i in range(d)],1); e=np.where(np.isnan(e),np.inf,e); s=np.zeros(N)
            for i in range(d): s=bx.up(s+e[:,i])
            c=bx.dn(G[key].v.a-s); L[key]=np.where(g['dom']|(key in FREE),np.fmax(np.where(np.isnan(F[key].v.a),-np.inf,F[key].v.a),np.where(np.isnan(c),-np.inf,c)),-np.inf)
            good=np.isfinite(s)&(s>0)&(G[key].v.a>0); sens+=np.where(good[:,None],e/np.where(good,s,1)[:,None]*np.where(good,np.minimum(G[key].v.a/np.where(good,s,1),1),0)[:,None],0)
        ok=okf(L)|inf; ev+=N; p=np.prod(hi-lo,axis=1); vol+=p[ok].sum(); lv+=int(ok.sum()); B=B[~ok]; sens=sens[~ok]
        if len(B):
            wd=(B[:,:,1]-B[:,:,0])/W; sc=sens/np.maximum(sens.sum(1),1e-9)[:,None]+.15; k=(sc*wd**.5).argmax(1); i=np.arange(len(B)); md=B[i,k].mean(1); Lb=B.copy(); Lb[i,k,1]=md; R=B.copy(); R[i,k,0]=md; st.append(np.concatenate([Lb,R]))
    left=sum(map(len,st)); print(kind,rg or '','scale',SC,f'verified {vol/tot:.6f} leaves {lv} evaluated {ev} open {left} {time.time()-t0:.0f}s','COMPLETE' if not left else '')
    if left: b=np.concatenate(st); j=np.prod((b[:,:,1]-b[:,:,0])/W,axis=1).argmin(); print('   smallest open',b[j].round(5).tolist())
if __name__=='__main__':
    z=sys.argv; SC=float(z[5]) if len(z)>5 else 1.0; run(z[1],float(z[2]),[float(z[3]),float(z[4])] if len(z)>4 else None)
