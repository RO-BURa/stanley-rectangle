"""Case check for Theorem 13: six squares in a 1 x 70/41 rectangle have total at most 3.
    python3 six.py          checks the list six_graphs.json (about a minute)
    python3 six.py find     computes the list again
Needs numpy, scipy and python-sat. The linear programs are in floating point and only choose the case splits. Every final case is
then checked with exact fractions: a combination of the inequalities, with multipliers >= 0, gives total <= 3.
That the list of graphs is complete is decided by a SAT solver.
Variables: sides s0..s5 and b0..b5 with b = s - s/u, u = cos t + sin t. The inequalities are explained in PROOF.md."""
import json,os
import itertools,sys,numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
def G(r,x):
    if r==1:return 1.
    if r==2:return min(x,2)
    if r==3:return x+.5 if x<=1.5 else 2. if x<=2 else min(x,3)
    if r==4:return 2. if x<=4/3 else x+2/3 if x<=5/3 else (x+3)/2 if x<=2 else x+.5 if x<=2.5 else 3 if x<=3 else min(x,4)
    if r==5:return 2*x if x<=1.2 else 2+x/3 if x<=1.5 else x+1 if x<=2 else 1+G(4,x-1)
def paths(E,n):
    S={}
    for a,b in E:S.setdefault(a,[]).append(b)
    out=[[a,b] for a,b in E];f=out[:]
    while f:
        f=[p+[k] for p in f for k in S.get(p[-1],()) if k not in p];out+=f
    return out
class M:
    def __init__(s,n,x,T,tb=None):
        s.n=n;s.x=x;s.T=T;A=[];b=[]
        for i in range(n):
            for c0,c1 in((0,.293),(.25,0),(.36,-.2),(.5,-.414),(.16,.2),(.09,.4)):
                v=np.zeros(2*n);v[n+i]=1;v[i]=-c1;A.append(v);b.append(c0)
        for r in range(1,n):
            for S in itertools.combinations(range(n),r):
                v=np.zeros(2*n);v[list(S)]=1;A.append(v);b.append(G(r,x))
        s.A=np.array(A);s.b=np.array(b);s.c=np.r_[-np.ones(n),np.zeros(n)]
    def rows(s,X,Y):
        A=[];b=[];sup=[]
        for ax,E,rhs in((0,X,s.x),(1,Y,1.)):
            for p in paths(E,s.n):
                v=np.zeros(2*s.n);v[p]=1
                for i in p[1:-1]:v[s.n+i]=-1
                A.append(v);b.append(rhs);sup.append([(ax,p[i],p[i+1]) for i in range(len(p)-1)])
            for a,c in E:
                for t in(.05,.1,.2,.3,.4):
                    for m,d in((c,a),(a,c)):
                        v=np.zeros(2*s.n);v[s.n+m]=1;v[m]=1/t-t/2;v[d]=1/t;A.append(v);b.append(rhs/t);sup.append([(ax,a,c)])
        return A,b,sup
    def lp(s,X,Y,ex=()):
        A,b,sup=s.rows(X,Y)
        A=np.vstack([s.A]+A+[e[0] for e in ex]);bb=np.r_[s.b,b,[e[1] for e in ex]]
        r=linprog(s.c,A_ub=A,b_ub=bb,bounds=[(0,1)]*s.n+[(0,.3)]*s.n,method='highs')
        if r.status==2:return -9,None,None
        k=len(s.b);use=set()
        for i,m in enumerate(r.ineqlin.marginals[k:k+len(sup)]):
            if m<-1e-9:use|=set(sup[i])
        return -r.fun-s.T,r.x,use
def split(es):return [e[1:] for e in es if e[0]==0],[e[1:] for e in es if e[0]==1]
def group(n):
    P=np.array(list(itertools.permutations(range(n))));return P
class Cov:
    def __init__(s,n):
        from pysat.solvers import Cadical153
        s.n=n;s.P=group(n);s.S=Cadical153()
        for a,b in itertools.combinations(range(n),2):s.S.add_clause([s.v(0,a,b),s.v(0,b,a),s.v(1,a,b),s.v(1,b,a)])
    def v(s,ax,a,b):return 1+ax*s.n*s.n+a*s.n+b
    def orbit(s,es):
        ax=np.array([e[0] for e in es]);a=np.array([e[1] for e in es]);b=np.array([e[2] for e in es])
        pa=s.P[:,a];pb=s.P[:,b];out=[]
        for fx in(0,1):
            for fy in(0,1):
                f=np.where(ax==0,fx,fy).astype(bool)
                out.append(1+ax*s.n*s.n+np.where(f,pb,pa)*s.n+np.where(f,pa,pb))
        o=np.sort(np.vstack(out),axis=1);return np.unique(o,axis=0)
    def block(s,es):
        o=s.orbit(es)
        for c in (-o).tolist():s.S.add_clause(c)
        return len(o)
    def model(s):
        if not s.S.solve():return None
        m=set(l for l in s.S.get_model() if l>0);es=[]
        for a,b in itertools.combinations(range(s.n),2):
            for e in((0,a,b),(0,b,a),(1,a,b),(1,b,a)):
                if s.v(*e) in m:es.append(e);break
        return es
def add(*ps):
    r={}
    for p in ps:
        for i,t in p.items(): r[i]=r.get(i,0)+t
    return r
K3=[(3/50,1/3),(3/40,21/50),(23/250,1/2),(1/8,2/3),(4/25,4/5),(27/100,None)]
SF=[(.5,.5,6/5,1/3,1/3),(1/5,1/5,4/3,.15,.12)]
class Tr:
    def __init__(s,m,X,Y,extra=()):
        s.m=m;n=s.n=m.n;L=m.x;N=n;SX=set(X);SY=set(Y)
        def V(d):
            v=np.zeros(2*n)
            for i,t in d.items():v[i]+=t
            return v
        A,b,_=m.rows(X,Y);s.A=np.vstack([m.A]+A);s.b=np.r_[m.b,b];ine=[]
        for v,r in extra:s.A=np.vstack([s.A,v]);s.b=np.r_[s.b,r]
        def c(d,q):return (V(d),float(q))
        def prefixes(a,E,left,bad):
            # simple paths ending at a (left) / starting at a (right), as (vector of path, size vector of a)
            out=[({a:1},{a:1})]
            st=[[a]]
            while st:
                p=st.pop()
                for k in range(n):
                    e=(k,p[-1]) if left else (p[-1],k)
                    if e in E and k not in p and k!=bad:
                        q=p+[k];st.append(q)
                        d={i:1 for i in q}
                        for i in q[:-1]:d[N+i]=-1
                        out.append((d,{a:1,N+a:-1}))
            return out
        def sc(d,t):return {i:v*t for i,v in d.items()}
        def side(mm,nb,left,SX,SY,H):
            o=[]
            for a in nb:
                for pv,av in prefixes(a,SX,left,mm):
                    used=frozenset(i for i in pv if i<n)
                    if len(pv)==1:o.append((add({N+mm:-.5},pv),0,[],'F',used))
                    na=sc(av,-1)
                    o.append((pv,0,[c(add(na,{mm:-.5}),-H)],'O',used))
                    for up in(1,0):
                        Us=[u for u in range(n) if ((a,u) in SY if up else (u,a) in SY)];Ds=[d for d in range(n) if ((mm,d) in SY if up else (d,mm) in SY)]
                        for u in Us:
                            for d in Ds:
                                o.append((pv,0,[c(add(na,{u:-1},{mm:-1/3}),-H),c(add(na,{d:-1},{mm:-1/3}),-H),c(add(av,{mm:-4/3}),0)],'S',used))
                                for wc,kc,R,lw,lk in SF:
                                    c0=[c(add(na,{u:-1},{mm:-wc}),-H),c(add(av,{mm:-R}),0)]
                                    o.append((add({N+mm:.5},pv,sc(av,lw+lk),{u:lw},{d:lk}),(lw+lk)*H,c0+[c(add(na,{d:-1},{mm:-kc}),-H),c(add(av,{d:1}),H)],'T',used))
                                    o.append((add({N+mm:.5},pv,sc(av,lw),{u:lw}),lw*H,c0+[c(add(na,{d:-1}),-H)],'T',used))
            for a,b2 in SY:
                if a in nb and b2 in nb:
                    for pv,av in prefixes(a,SX,left,mm):
                        for pw,aw in prefixes(b2,SX,left,mm):
                            used=frozenset(i for i in list(pv)+list(pw) if i<n)
                            o.append((add(sc(pv,.5),sc(pw,.5),sc(av,.5),sc(aw,.5)),.5*H,[c(add(av,{mm:-1.293}),0),c(add(aw,{mm:-1.293}),0)],'P',used))
            return o
        for SX,SY,L,H in((SX,SY,m.x,1.),(SY,SX,1.,m.x)):
            for mm in range(n):
                LN=[i for i in range(n) if (i,mm) in SX];RN=[i for i in range(n) if (mm,i) in SX]
                if not LN or not RN:continue
                ls=side(mm,LN,1,SX,SY,H);rs=side(mm,RN,0,SX,SY,H)
                # F with prefixes: loss of a° is at most F
                for a in LN:
                    for pv,av in prefixes(a,SX,1,mm)[1:]:ls.append((add({N+mm:-.5},pv),0,[],'F',frozenset()))
                for a in RN:
                    for pv,av in prefixes(a,SX,0,mm)[1:]:rs.append((add({N+mm:-.5},pv),0,[],'F',frozenset()))
                for a in ls:
                    for b2 in rs:
                        if (a[3]=='F')and(b2[3]=='F'):continue
                        ine.append((V(add({mm:1},a[0],b2[0])),L+a[1]+b2[1],a[2]+b2[2],a[3]+b2[3]))
                for a in LN:
                    for o in RN:
                        if a==o:continue
                        for pv,av in prefixes(a,SX,1,mm):
                            for pw,aw in prefixes(o,SX,0,mm):
                                na=sc(av,-1);no=sc(aw,-1)
                                ine.append((V(add(pv,pw,{mm:1})),L,[c(add(na,no,{mm:-1}),-2*H)],'c0'))
                                # A+O+B <= L + k(2H-A-O-B) when 2H-A-O-B in [0,e0]*H and O>=o0
                                S3=add(av,aw,{mm:1})
                                for k,E in K3:
                                    ine.append((V(add(pv,pw,{mm:1},sc(S3,k))),L+2*H*k,([c(add(na,no,{mm:-1-E}),-2*H)] if E else [])+[c(S3,2*H)],'c3'))
                                for d in range(n):
                                    if d in(a,o):continue
                                    if (mm,d) in SY or (d,mm) in SY:
                                        ine.append((V(add(pv,pw,{mm:1.5,d:.5,N+mm:-.5})),L+.5*H,[c(add(na,no,{mm:-1,d:-1}),-2*H),c(add(na,{mm:-1}),-H),c(add(no,{mm:-1}),-H)],'c4'))
        SX=set(X);SY=set(Y)
        for fx in(0,1):
            for fy in(0,1):
                rx=lambda p,q:(q,p) if fx else (p,q); ry=lambda p,q:(q,p) if fy else (p,q)
                for a,b2,cc,d in itertools.permutations(range(n),4):
                    if ry(a,b2) not in SY or ry(cc,d) not in SY or rx(a,cc) not in SX or rx(b2,d) not in SX or rx(b2,cc) not in SX:continue
                    for o in range(n):
                        if o in(a,b2,cc,d) or rx(cc,o) not in SX or rx(d,o) not in SX:continue
                        co=[c({a:-1,b2:-1,cc:-1-.16,d:-1},-2),c({b2:-1,cc:-1},-1),c({a:-1,d:-1,cc:-.5},-1),c({a:-1,b2:-1,d:-.4},-1),c({a:-1,b2:-1,cc:-.4},-1),c({a:1,cc:-1.2},0),c({b2:1,d:-1.2},0),c({o:-1,cc:-1},-1),c({b2:-1,cc:-1,d:-1,o:-1},-2)]
                        ine.append((V({a:1,b2:1,cc:1,d:1,o:1}),m.x+1,co,'cor'))
        s.ine=ine
    def solve(s,ex):
        A=np.vstack([s.A]+[e[0][None] for e in ex]);b=np.r_[s.b,[e[1] for e in ex]]
        r=linprog(s.m.c,A_ub=A,b_ub=b,bounds=[(0,1)]*s.n+[(0,.3)]*s.n,method='highs')
        if r.status==2:return -9.,None
        return -r.fun-s.m.T,r.x
    def run(s,mx,w=6):
        s.k=0;s.lv=0;s.mx=mx;s.w=w;s.stuck=None;return s.rec([],frozenset())
    def rec(s,ex,used):
        s.k+=1
        if s.k>s.mx:s.stuck=('limit',);return False
        v,z=s.solve(ex)
        if v<=1e-7:s.lv+=1;return True
        key=lambda p,q:(p.tobytes(),q);kn=set(key(e[0],e[1]) for e in ex);cand=[]
        for ii,(vec,r,co,_) in enumerate(s.ine):
            if ii in used:continue
            g=vec@z-r
            if g<=1e-7:continue
            c2=[j for j in range(len(co)) if key(*co[j]) not in kn]
            cand.append((sum(co[j][0]@z>co[j][1]+1e-7 for j in c2),len(c2),-g,ii,c2))
        if not cand:s.stuck=(v,z);return False
        cand.sort(key=lambda t:t[:4]);best=None
        for uns,_,_,ii,c2 in cand[:s.w]:
            vec,r,co,_=s.ine[ii];sv=s.solve(ex+[(vec,r)])[0];op=int(sv>1e-7);mx=max(sv,0);pre=[]
            for j in c2:
                p,q=co[j];cv=s.solve(ex+pre+[(-p+0.,-q)])[0];op+=cv>1e-7;mx+=max(cv,0);pre.append((p,q))
            if best is None or (op,mx)<best[0]:best=((op,mx),ii,c2)
        _,ii,c2=best;vec,r,co,_=s.ine[ii];us=used|{ii};pre=[]
        for j in c2:
            p,q=co[j]
            if not s.rec(ex+pre+[(-p+0.,-q)],us):return False
            pre.append((p,q))
        return s.rec(ex+pre+[(vec,r)],us)
def fr(v):return Fr(float(v)).limit_denominator(10**6)
def exact_leaf(t,ex,T):
    n=t.n;A=np.vstack([t.A]+[e[0][None] for e in ex]);b=np.r_[t.b,[e[1] for e in ex]]
    A2=np.vstack([A,-np.eye(2*n)]);b2=np.r_[b,np.zeros(2*n)]   # s,b >= 0 ; no upper bounds used except in A
    r=linprog(t.m.c,A_ub=A2,b_ub=b2,bounds=(None,None),method='highs')
    if r.status==2:
        N=len(b2);q=linprog(np.r_[np.zeros(2*n),1],A_ub=np.c_[A2,-np.ones(N)],b_ub=b2,bounds=[(None,None)]*(2*n)+[(0,None)],method='highs');y=-q.ineqlin.marginals;obj=[Fr(0)]*(2*n);tgt=None
    else:y=-r.ineqlin.marginals;obj=[Fr(1)]*n+[Fr(0)]*n;tgt=T
    I=[i for i in range(len(y)) if y[i]>1e-9]
    R=[[fr(v) for v in A2[i]] for i in I];B=[fr(b2[i]) for i in I]
    # solve exactly for multipliers on this support: sum y_i R_i = obj (least change): gaussian elimination, free vars set to rounded values
    m=len(I);M=[[R[k][j] for k in range(m)]+[obj[j]] for j in range(2*n)]
    if tgt is None: M.append([Fr(1)]*m+[Fr(1)])
    piv=[];row=0
    for col in range(m):
        p=next((i for i in range(row,len(M)) if M[i][col]!=0),None)
        if p is None:continue
        M[row],M[p]=M[p],M[row];pv=M[row][col];M[row]=[a/pv for a in M[row]]
        for i in range(len(M)):
            if i!=row and M[i][col]!=0:
                f=M[i][col];M[i]=[a-f*c for a,c in zip(M[i],M[row])]
        piv.append(col);row+=1
    if any(M[i][m]!=0 for i in range(row,len(M))):return False,'incons'
    free=[c for c in range(m) if c not in piv];sol=[Fr(0)]*m
    for c in free:sol[c]=Fr(float(y[I[c]])).limit_denominator(10**4)
    for i,c in enumerate(piv):sol[c]=M[i][m]-sum(M[i][f]*sol[f] for f in free)
    if min(sol)<0:return False,'neg %g'%float(min(sol))
    for j in range(2*n):assert sum(sol[k]*R[k][j] for k in range(m))==obj[j]
    val=sum(s*c for s,c in zip(sol,B))
    return (val<=tgt if tgt is not None else val<0),float(val)
class Cert(Tr):
    def rec(s,ex,used):
        v,z=s.solve(ex) if s.k<s.mx else (9,None)
        if v<=1e-7:
            s.k+=1;s.lv+=1;ok,w=exact_leaf(s,ex,s.TT);s.bad+=(not ok)
            if not ok:s.msg.append((v,w))
            return True
        return super().rec(ex,used)

def minimal(m,es,use):
    cur=[e for e in es if use is None or e in use]
    if m.lp(*split(cur))[0]>1e-7:cur=es
    for e in cur[:]:
        s=[f for f in cur if f!=e]
        if m.lp(*split(s))[0]<=1e-7:cur=s
    return cur
def find(n,m):
    """graphs such that every complete graph contains one of them, up to renumbering and reflections"""
    C=Cov(n);out=[]
    while True:
        es=C.model()
        if es is None:return out
        v,_,u=m.lp(*split(es))
        cur=es if v>1e-7 else minimal(m,es,u)
        C.block(cur);out.append(cur);print(len(out),'graphs, last one has',len(cur),'edges',flush=True)
def job(e):
    X,Y=split(e);ex=[]
    for o in range(N):
        if max(sum(b==o for a,b in X),sum(a==o for a,b in X))==N-1:w=np.zeros(2*N);w[o]=1;ex.append((w,.8))   # Lemma E
    t=Cert(MOD,X,Y,ex);t.TT=T;t.bad=0;t.msg=[];r=t.run(3000);return r,t.lv,t.bad
N=6;XX=Fr(70,41);T=Fr(3);MOD=M(N,float(XX),3.)
FILE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'six_graphs.json')
if __name__=='__main__':
    from multiprocessing import Pool
    if sys.argv[1:]==['find']:
        json.dump(find(N,MOD),open(FILE,'w'));print('written');sys.exit()
    H=[[tuple(e) for e in es] for es in json.load(open(FILE))]
    with Pool() as q:R=q.map(job,H,chunksize=2)
    print('graphs',len(R),' closed',sum(r[0] for r in R),' cases',sum(r[1] for r in R),' cases that fail the exact check',sum(r[2] for r in R))
    C=Cov(N)
    for e in H:C.block(e)
    print('every graph contains one of them:',C.model() is None)
    t=np.linspace(0,1,20001);u=(1+t)/np.sqrt(1+t*t)   # the one-variable inequalities of the lemma on three squares
    print('largest g(E) - kappa E (needs < -0.00008):',max(((1-1/u)-t*(u-1+1/u-E)-k*E).max() for k,E in K3 if E))
