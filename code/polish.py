"""Numerical search for good layouts of n squares in a 1 x X rectangle: random starts from search.c-like annealing (gen), then
sequential linear programming to about 1e-12. Evidence only.   python3 polish.py X n [starts] [seed] [minimum tilt]   (build: gcc -O3 -ffast-math start.c -o gen -lm)"""
import sys,subprocess,numpy as np,math
from scipy.optimize import linprog
def cons(z,X,H=1.0):
    n=len(z)//4;q=z.reshape(n,4);A=[];b=[]
    # rows: A dz <= b  (slack>=0)
    for i in range(n):
        x,y,s,t=q[i];t0=round(t/(math.pi/2))*(math.pi/2);e=t-t0;c,m=math.cos(e),math.sin(e)
        for sg in(1,-1):
            w=c+sg*m;dw=-m+sg*c
            for ax,(p,hi) in enumerate(((x,X),(y,H))):
                for d in(1,-1):
                    r=np.zeros(4*n);r[4*i+ax]=d;r[4*i+2]=w/2;r[4*i+3]=s*dw/2
                    A.append(r);b.append((hi-p if d==1 else p)-s*w/2)
    for i in range(n):
        for j in range(i+1,n):
            best=None
            for a,o in((i,j),(j,i)):
                e=q[o][3]-q[a][3];e-=round(e/(math.pi/2))*(math.pi/2);c,m=math.cos(e),abs(math.sin(e))
                for k in range(4):
                    th=q[a][3]+k*math.pi/2;D=(q[o][0]-q[a][0])*math.cos(th)+(q[o][1]-q[a][1])*math.sin(th)
                    g=D-q[a][2]/2-q[o][2]/2*(c+m)
                    if best is None or g>best[0]:best=(g,a,o,th,D,e)
            g,a,o,th,D,e=best
            ct,st=math.cos(th),math.sin(th);dx=q[o][0]-q[a][0];dy=q[o][1]-q[a][1]
            for sg in(1,-1):
                w=math.cos(e)+sg*math.sin(e);dw=-math.sin(e)+sg*math.cos(e)
                r=np.zeros(4*n);r[4*o]=-ct;r[4*a]=ct;r[4*o+1]=-st;r[4*a+1]=st
                r[4*a+3]-=(-dx*st+dy*ct);r[4*a+2]+=.5;r[4*o+2]+=w/2;r[4*o+3]+=q[o][2]*dw/2;r[4*a+3]-=q[o][2]*dw/2
                A.append(r);b.append(D-q[a][2]/2-q[o][2]/2*w)
    return np.array(A),np.array(b)
def total(z):return z[2::4].sum()
def polish(z,X,it=60,R=.03,H=1.0):
    n=len(z)//4;c=np.zeros(4*n);c[2::4]=-1
    A,b=cons(z,X,H);merit=lambda z,b:total(z)-4*np.minimum(b,0).__neg__().sum()
    m0=merit(z,b)
    for _ in range(it):
        N=len(b)
        # elastic
        AA=np.hstack([A,-np.ones((N,1))]);cc=np.r_[c,20.]
        bd=[]
        for i in range(n):bd+=[(-R,R),(-R,R),(max(-R,1e-6-z[4*i+2]),R),(-2*R,2*R)]
        r=linprog(cc,A_ub=AA,b_ub=b,bounds=bd+[(0,None)],method='highs')
        if r.status!=0:R/=4;continue
        z2=z+r.x[:-1];A2,b2=cons(z2,X,H);m2=merit(z2,b2)
        if m2>m0-1e-13:
            d=m2-m0;z,A,b,m0=z2,A2,b2,m2
            if d<1e-11 and b.min()>-1e-11 and R<1e-3:break
            if d<1e-7:R/=3
            else: R=min(R*1.3,.05)
        else:R/=3
        if R<1e-9:break
    # make feasible
    v=max(0,-b.min())
    return total(z)-n*3*v,v,z
def job(a):
    X,n,R,seed,frac,tm=a
    o=subprocess.run(['./gen',repr(X),str(n),str(R),str(tm),str(seed)],capture_output=True,text=True).stdout.split('\n')
    L=sorted([list(map(float,l.split())) for l in o if l],reverse=True)[:int(R*frac)]
    out=[]
    for l in L:
        t,v,z=polish(np.array(l[1:]),X);out.append((t,v,z))
    out.sort(key=lambda t:-t[0]);return X,n,len(out),out[:3],sum(o[0]>out[0][0]-1e-6 for o in out)

if __name__=='__main__':
    a=sys.argv[1:]+[None]*5
    r=job((float(a[0]),int(a[1]),int(a[2] or 200),int(a[3] or 1),.4,float(a[4] or 0)))
    for t,v,z in r[3]:print('%.9f'%t,'sides',z[2::4].round(4).tolist(),'tilts',(z[3::4]*180/np.pi%90).round(2).tolist())
