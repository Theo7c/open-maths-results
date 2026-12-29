"""Job AR driver. ar-run.py y0 y1 ny nu0 nu1 nn batch seconds log : grid of boxes over [y0,y1]x[nu0,nu1]; a box that stays open is halved (longer side first, at most 6 times). One log line per closed box."""
import sys,time,importlib; sys.dont_write_bytecode=True; import numpy as np; b=importlib.import_module('ar-box'); c=importlib.import_module('ar-cap')
def go(L,batch,tmax,out):
    t=time.process_time(); done=0; op=[]
    while L and time.process_time()-t<tmax:
        q,L=L[:batch],L[batch:]; Q=np.array([x[:4] for x in q])
        try: B=b.Box(*Q.T).run(); w=list(B.why)
        except AssertionError as e:
            w=[('assert',str(e)[:60])]*len(q); B=None
        ids=[i for i in range(len(q)) if w[i] is None]; r={}
        if ids: cs=np.floor(B.cs[ids]*1e4-.5)/1e4; R,_=c.caps(B,cs,np.array(ids)); r=dict(zip(ids,R))
        for i,x in enumerate(q):
            if i in r and r[i][0] is None: done+=1; f=r[i][5]; print('OK %.17g %.17g %.17g %.17g k %.5f t* %.2f sweep %.3f far %.3f c*/n>= %.4f a0 %.17g share %.3f caps %.3f lam<= %.3f V %.4f %.4f'%(*x[:4],B.k.c[i,0],B.ts[i],B.sw[i],B.swf[i],np.floor(B.cs[i]*1e4-.5)/1e4,*r[i][1:5],f[0],f[1]),file=out,flush=True)
            else:
                y=w[i] or r[i][0]; print('# open',x,y,file=out,flush=True)
                if x[4]>=6: op.append((x,y)); continue
                y0,y1,n0,n1,d=x; m,n=(y0+y1)/2,(n0+n1)/2; L+=[(y0,m,n0,n1,d+1),(m,y1,n0,n1,d+1)] if (y1-y0)>8*(n1-n0) else [(y0,y1,n0,n,d+1),(y0,y1,n,n1,d+1)]
    print('# closed',done,'left',len(L),'open',len(op),op[:3],'cpu %.1f s'%(time.process_time()-t),'low',getattr(B,'low',None),file=out,flush=True); return done,L,op
if __name__=='__main__':
    y0,y1=map(float,sys.argv[1:3]); ny=int(sys.argv[3]); n0,n1=map(float,sys.argv[4:6]); nn,ba=int(sys.argv[6]),int(sys.argv[7]); g=np.linspace(y0,y1,ny+1); h=np.linspace(n0,n1,nn+1)
    go([(float(g[i]),float(g[i+1]),float(h[j]),float(h[j+1]),0) for i in range(ny) for j in range(nn)],ba,float(sys.argv[8]),open(sys.argv[9],'a') if len(sys.argv)>9 else sys.stdout)
