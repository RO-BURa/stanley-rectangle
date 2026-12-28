"""Exact method for n squares in a 1 x x rectangle (PROOF.md, section 7B).
    python3 exact_search.py 6            Theorems 13 and 14, six squares (about a minute)
    python3 exact_search.py 7 D [i ...]  seven squares, x = 3/2, bound 3 + D (D > 0) for the graphs number i ... (default: all; about 17 minutes on two cores for D = 1/100)
    python3 exact_search.py 7 list       only the check that the list of graphs is complete
Variables of a square: side s, centre X, Y, E = s(cos t + sin t)/2 (half box), C = s(cos t - sin t)/2, g = s/(2(cos t + sin t)), 0 <= t <= 45 degrees.
All facts are linear in these. A tree of cases is searched with floating point linear programs. Every final case is checked with exact
fractions: a combination of the facts with multipliers >= 0 gives total <= T. All coefficients are rounded to the safe side.
The linear programs are solved by flp.cpp (compiled at the first run).
Needs numpy, scipy, python-sat and g++."""
import os,sys,time,itertools,math,json
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
def split(es):return [tuple(e[1:]) for e in es if e[0]==0],[tuple(e[1:]) for e in es if e[0]==1]
def group(n):return np.array(list(itertools.permutations(range(n))))
def Gf(r,x):
    if r==1:return 1.
    if r==2:return min(x,2)
    if r==3:return x+.5 if x<=1.5 else 2. if x<=2 else min(x,3)
    if r==4:return 2. if x<=4/3 else x+2/3 if x<=5/3 else (x+3)/2 if x<=2 else x+.5 if x<=2.5 else 3 if x<=3 else min(x,4)
    if r==5:return 2*x if x<=1.2 else 2+x/3 if x<=1.5 else x+1 if x<=2 else 1+G(4,x-1)
    if r==6:return {4/3:8/3,1.5:3.}[x]     # Theorems 14 and 13, used for seven squares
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
    def model(s):return None
class CovO(Cov):
    """relations 'a before b' of intervals [X-g,X+g] on each axis: both are interval orders; every pair is related on some axis"""
    def __init__(s,n):
        super().__init__(n);R=range(n)
        for ax in(0,1):
            v=lambda a,b:s.v(ax,a,b)
            for a in R:
                for b in R:
                    if a<b:s.S.add_clause([-v(a,b),-v(b,a)])
                    for c in R:
                        if len({a,b,c})==3:s.S.add_clause([-v(a,b),-v(b,c),v(a,c)])
                        for d in R:
                            # a<b, c<d  => a<d or c<b
                            if a!=b and c!=d and a!=c and b!=d:
                                cl=[-v(a,b),-v(c,d)]
                                if a!=d:cl.append(v(a,d))
                                if c!=b:cl.append(v(c,b))
                                s.S.add_clause(cl)
    def model(s):
        if not s.S.solve():return None
        m=set(l for l in s.S.get_model() if l>0)
        return [(ax,a,b) for ax in(0,1) for a in range(s.n) for b in range(s.n) if a!=b and s.v(ax,a,b) in m]
K1=.707106782
# all coefficients are multiples of 1e-10 and rounded to the safe side, so that rows can be recovered exactly
def dn(v,g=1e9):return math.floor(v*g-1e-5)/g
def up_(v,g=1e9):return math.ceil(v*g+1e-5)/g
def Cof(k):return math.sqrt(max(0,.5-k*k))
def tanof(k):c=Cof(k);return (k-c)/(k+c)
def c_dn(k):return .5 if k==.5 else max(0.,dn(Cof(k)))
def tan_up(k):return 0. if k==.5 else min(1.,up_(tanof(k)))
def tan_dn(k):return 0. if k==.5 else max(0.,dn(tanof(k)))
class P12:
    def __init__(s,n,x,T,X,Y,mins=0.):
        s.n=n;s.x=x;s.T=T;s.N=6*n;s.WX=set(X);s.WY=set(Y);N=s.N
        s.rows=[];n_=n
        v=lambda c:(lambda i:{c*n+i:1.})
        S,XX,YY,E,C,g=[v(c) for c in range(6)];s.vars=(S,XX,YY,E,C,g)
        for i in range(n):
            s.base({i:.5},E(i));s.base(s.D((1,E(i)),(1,C(i))),S(i));s.base(E(i),{i:K1})
            s.base(C(i),g(i));s.base(g(i),{i:.5})
            s.chord(i,.5,K1,s.rows)
            for k in(1.,.85,.707):s.base({i:k,5*n+i:-1.,3*n+i:-k*k},{None:0.})
            for P,L in((XX,x),(YY,1.)):s.base(E(i),P(i));s.base(s.D((1,P(i)),(1,E(i))),{None:L})
            if mins:s.base({None:mins},S(i))
        s.iv0={i:(.5,K1) for i in range(n)}
        for r in range(1,n):
            if r>2 and r<n and Gf(r,x)>=sum(1 for _ in range(r)):continue
            for K in itertools.combinations(range(n),r):s.base({i:1. for i in K},{None:Gf(r,x)})
        for W,P in((s.WX,XX),(s.WY,YY)):
            for a,b in W:s.base(s.D((1,g(a)),(1,g(b)),(1,P(a))),P(b))
        s.ine=[];s.alts=[];s.cache={};s.mat={}
        s.build()
        s.ine=[(f[0],[(c[0],c[1],KK(*c),KK(-c[0],-c[1])) for c in f[1]],f[2],f[3]) for f in s.ine]
    def D(s,*ts):
        r={}
        for c,d in ts:
            for k,v in d.items():r[k]=r.get(k,0)+c*v
        return r
    def row(s,a,b):      # a<=b
        d=s.D((1,a),(-1,b));v=np.zeros(s.N)
        for k,c in d.items():
            if k is not None:v[k]+=c
        return v,-float(d.get(None,0))
    def base(s,a,b):s.rows.append(s.row(a,b))
    def chord(s,i,k1,k2,out):
        n=s.n;c1,c2=c_dn(k1),c_dn(k2);sl=dn((c2-c1)/(k2-k1),5e8)
        out.append(s.row({i:(.5-sl/2 if k1==.5 else dn(c1-sl*k1)),3*n+i:sl},{4*n+i:1.}))                 # C above the chord
        g1=.5 if k1==.5 else up_(1/(4*k1));g2=up_(1/(4*k2));sg=up_((g2-g1)/(k2-k1),5e8)
        out.append(s.row({5*n+i:1.},{i:(.5-sg/2 if k1==.5 else up_(g1-sg*k1)),3*n+i:sg}))                  # g below the chord
        out.append(s.row({i:k1},{3*n+i:1.}));out.append(s.row({3*n+i:1.},{i:k2}))
        return out
    def fact(s,concl,conds,tag,sign=()):
        s.ine.append((s.row(*concl),[s.row(*c) for c in conds],tag,sign))
    def build(s):
        n=s.n;S,XX,YY,E,C,g=s.vars;D=s.D;one=lambda c:{None:c}
        for P,R,W,W2,ax,H in((XX,YY,s.WX,s.WY,0,1.),(YY,XX,s.WY,s.WX,1,s.x)):
            for p,q in W:
                # a = inner square, b = whole square
                for a,b,before in((p,q,True),(q,p,False)):
                    dist=D((1,P(q)),(-1,P(p)));lo=D((1,R(a)),(-1,g(a)));hi=D((1,R(a)),(1,g(a)))
                    s.fact((D((1,g(a)),(.5,S(b))),dist),[(lo,R(b)),(R(b),hi)],'cen')
                    for sg in(1,-1):
                        s0=(1 if before else -1) if ax==0 else (-1 if before else 1)
                        ve=D((1,R(b)),(s0*sg,C(b)))
                        s.fact((D((1,g(a)),(1,E(b))),dist),[(lo,ve),(ve,hi)],'ver',((b,sg),))
                # both vertices covered
                # one line through both: boxes
            oth=W2
            for a,b in oth:          # a before b along R ; skewer overlap along P
                ov=[(D((1,P(b)),(-1,C(b))),D((1,P(a)),(1,C(a)))),(D((1,P(a)),(-1,C(a))),D((1,P(b)),(1,C(b))))]
                if (a,b) in W or (b,a) in W:continue
                lo,hi=(-1,1) if ax==0 else (1,-1)
                for sg in(1,-1):
                    e=D((1,P(b)),(lo*sg,C(b)))
                    s.fact((D((1,R(a)),(-1,E(a)),(1,S(a))),D((1,R(b)),(-1,E(b)))),[(D((1,P(a)),(-1,C(a))),e),(e,D((1,P(a)),(1,C(a))))],'boxl',((b,sg),))
                    e=D((1,P(a)),(hi*sg,C(a)))
                    s.fact((D((1,R(a)),(1,E(a)),(1,S(b))),D((1,R(b)),(1,E(b)))),[(D((1,P(b)),(-1,C(b))),e),(e,D((1,P(b)),(1,C(b))))],'boxh',((a,sg),))
            for r in range(3,n):
                for K in itertools.combinations(range(n),r):
                    pr=list(itertools.combinations(K,2))
                    if any((a,b) in W or (b,a) in W or not((a,b) in oth or (b,a) in oth) for a,b in pr):continue
                    s.fact(({i:1. for i in K},one(H)),[c for a,b in pr for c in((D((1,P(b)),(-1,C(b))),D((1,P(a)),(1,C(a)))),(D((1,P(a)),(-1,C(a))),D((1,P(b)),(1,C(b)))))],'cliq')
        s.build_box()
    def build_box(s):
        n=s.n;S,XX,YY,E,C,g=s.vars;D=s.D
        for i,j in itertools.combinations(range(n),2):
            u=[];sm=D((1,S(i)),(1,S(j)));own=False
            for P,W in((XX,s.WX),(YY,s.WY)):
                for a,b in((i,j),(j,i)):
                    if (b,a) in W:own=True;continue
                    u.append([s.row(sm,D((1,P(b)),(1,E(b)),(-1,P(a)),(1,E(a))))])
            for a in(i,j):u.append([s.row(sm,D((2,E(a))))])
            s.alts.append((('box',i,j),u))
        s.IV=np.array([f[0][0] for f in s.ine]);s.IR=np.array([f[0][1] for f in s.ine])
    # facts that use the tilt interval of b
    def dyn(s,sig,iv):
        out=[]
        if len(s.mat)>1500:s.mat.clear();s.cache.clear()
        for b in range(s.n):
            key=(b,iv[b])
            if key not in s.cache:
                r=s.dyn_all({},iv,b);s.cache[key]=[(f[0],[(c[0],c[1],KK(*c),KK(-c[0],-c[1])) for c in f[1]],f[2],f[3]) for f in r]
                s.mat[key]=(np.array([f[0][0] for f in r]).reshape(-1,s.N),np.array([f[0][1] for f in r]))
            out.append(key)
        return out
    def dyn_all(s,sig,iv,bb):
        n=s.n;S,XX,YY,E,C,g=s.vars;D=s.D;out=[]
        for P,R,W,ax in((XX,YY,s.WX,0),(YY,XX,s.WY,1)):
            for p,q in W:
                for a,b,before in((p,q,True),(q,p,False)):
                    if b!=bb:continue
                    k1,k2=iv[b];t2=tan_up(k2);t1=tan_dn(k1)
                    dist=D((1,P(q)),(-1,P(p)));lo=D((1,R(a)),(-1,g(a)));hi=D((1,R(a)),(1,g(a)))
                    for sg in((sig[b],) if b in sig else (1,-1)):
                        s0=((1 if before else -1) if ax==0 else (-1 if before else 1))*sg   # vertex at R+s0*C
                        # position along s0: coordinate w = s0*(height-R(b)); a covers [w1,w2]
                        w1,w2=(D((1,lo),(-1,R(b))),D((1,hi),(-1,R(b)))) if s0>0 else (D((1,R(b)),(-1,hi)),D((1,R(b)),(-1,lo)))
                        d1=D((1,C(b)),(-1,w2))   # vertex minus upper end
                        out.append((s.row(D((1,g(a)),(1,E(b)),(-t2,d1)),dist),[s.row({None:0.},d1),s.row(D((-1,E(b))),w2)],('long',a,b,ax,round(k2,6)),((b,sg),)))
                        # gain part: covers beyond the centre: boundary >= s/2 + tan(t1) * offset  (for offsets in [0, C])
                        if t1>1e-6:
                            out.append((s.row(D((1,g(a)),(.5,S(b)),(t1,w2)),dist),[s.row({None:0.},w2),s.row(w2,C(b))],('gain',a,b,ax,round(k1,6)),((b,sg),)))
                            d2=D((1,w1),(-1,C(b)))   # starts beyond the vertex
                            out.append((s.row(D((1,g(a)),(1,E(b)),(-up_(1/t1),d2)),dist),[s.row({None:0.},d2)],('steep',a,b,ax,round(k1,6)),((b,sg),)))
        return out
def KK(p,q):
    m=np.abs(p).max();return (np.round(p/m,9)+0.).tobytes(),round(q/m,9)+0.
class S12(P12):
    PW=2
    EPS=2e-9
    def leaf(s,v):return True
    def tang(s,z,v):
        n=s.n;out=[];eps=max(2e-10,.05*v)
        for i in range(n):
            si,Ei,Ci,gi=z[i],z[3*n+i],z[4*n+i],z[5*n+i]
            if si<1e-6:continue
            r=math.hypot(Ei,Ci);
            if r>si*K1+eps:
                a,b=round(Ei/r,6),round(Ci/r,6);w=np.zeros(s.N);w[3*n+i]=a;w[4*n+i]=b;w[i]=-up_(math.sqrt((a*a+b*b)/2));out.append((w,0.))
            if si*si/(4*Ei)>gi+eps:
                k=round(si/(2*Ei),5);w=np.zeros(s.N);w[i]=k;w[3*n+i]=-k*k;w[5*n+i]=-1;out.append((w,0.))
        return out
    def score(s,v,vals):return sum((max(x,0)/v)**s.PW for x in vals if x>2e-9)
    def solve(s,TL,w=10):
        s.w=w;s.start(TL);iv=dict(s.iv0);return s.rec([],{},iv,frozenset(),1.)
    def child(s,ex,rows,sig,iv,used,wt):
        s.push(rows);k0=s.h.getNumRow()-len(rows);s.dep+=1
        try:r=s.rec(ex+rows,sig,iv,used,wt)
        finally:s.dep-=1;s.pop(s.h.getNumRow()-k0)
        return r
    def rec(s,ex,sig,iv,used,wt):
        s.k+=1;s.maxd=max(s.maxd,s.dep)
        if time.time()-s.t0>s.TL:s.stuck=('limit',);return False
        n=s.n;ex=list(ex);tn=0
        dy=s.dyn(sig,iv)
        while True:
            v,z=s.lp()
            if v<=s.EPS:
                if s.leaf(v):s.lv+=1;s.done+=wt;return True
                if z is None or v<-1e-7:             # no certificate: rebuild the linear program and solve it again
                    if hasattr(s,'reload'):s.reload(list(s.stk));v,z=s.slow();s.redo=getattr(s,'redo',0)+1
                    if z is None or v<=s.EPS:
                        s.lv+=1;s.done+=wt
                        if not s.leaf(v):s.hard.append(v)     # must stay empty; reported
                        return True
            t=s.tang(z,v) if tn<12 else []
            if t:tn+=1;s.push(t);ex+=t;continue
            kn=set(KK(p,q) for p,q in ex)
            cand=[];sgn={}
            def look(row,co,tag,sign,key):
                if row[0]@z<=row[1]+1e-9:return
                c2=[]
                for c in co:
                    if c[2] in kn:continue
                    if c[3] in kn:return
                    c2.append(c[:2])
                ok=all(p@z<=q+1e-9 for p,q in c2)
                for (i,sg) in sign:
                    if sig.get(i)==-sg:return
                    if i not in sig:
                        if ok:sgn.setdefault((i,sg),[]).append(row)
                        return
                cand.append((sum(p@z>q+1e-9 for p,q in c2),len(c2),row[1]-row[0]@z,key,row,c2,tag))
            for ii in np.nonzero(s.IV@z>s.IR+1e-9)[0]:
                if ii in used:continue
                f=s.ine[ii];look(f[0],f[1],f[2],f[3],ii)
            for key in dy:
                A_,b_=s.mat[key];C_=s.cache[key]
                if len(b_)==0:continue
                for q_ in np.nonzero(A_@z>b_+1e-9)[0]:
                    f=C_[q_];k=f[2]+f[3]
                    if k in used:continue
                    look(f[0],f[1],f[2][0],f[3],k)
            cand.sort(key=lambda t:t[:3]);free=[c for c in cand if c[1]==0][:15]
            if free:
                rows=[c[4] for c in free];s.push(rows);ex+=rows;used=used|{c[3] for c in free};continue
            break
        best=None;imp=[]
        for uns,_,_,key,row,c2,tag in cand[:s.w]:
            pre=[];rest=[]
            for p,q in c2:rest.append(s.val(pre+[(-p,-q)]));pre.append((p,q))
            if max(rest)<=2e-9:imp.append((key,pre+[row]));continue
            if imp:continue
            sc=s.score(v,rest+[s.val(pre+[row])])
            if best is None or sc<best[0]:best=(sc,'i',key,row,c2,tag)
        if imp:
            rows=[r for _,q in imp for r in q];return s.child(ex,rows,sig,iv,used|{k for k,_ in imp},wt)
        for key,alt in s.alts:
            if key in used or min(max(p@z-q for p,q in rows) for rows in alt)<=2e-9:continue
            vals=[s.val(r) for r in alt];sc=s.score(v,vals)
            if best is None or sc<best[0]:best=(sc,'a',key,[r for r,x in zip(alt,vals) if x>2e-9])
        # tilt intervals
        for i in range(n):
            si,Ei,Ci,gi=z[i],z[3*n+i],z[4*n+i],z[5*n+i];k=Ei/si;k1,k2=iv[i]
            gap=max(si*Cof(min(max(k,.5),K1))-Ci,gi-si*si/(4*Ei))
            if gap<1e-9 and not(k2-k1>1e-3 and k-.5>1e-6):continue
            # split near the current value, geometrically towards 1/2
            km=k if k1+.1*(k2-k1)<k<k2-.1*(k2-k1) else (.5+math.sqrt(max(k1-.5,1e-4*(k2-.5))*(k2-.5)) if k-.5<.1*(k2-k1) else (k1+k2)/2)
            km=round(km,9)
            if not(k1+2e-9<km<k2-2e-9):continue
            a,b=[],[];s.chord(i,k1,km,a);s.chord(i,km,k2,b);vals=[s.val(a),s.val(b)]
            if k1==.5 and s.EPS<1e-8 and vals[0]>2e-9:vals[0]=min(v,vals[0]/((km-.5)/(k2-.5))**2)     # smaller tilts are the same problem on a smaller scale
            sc=s.score(v,vals)+.01
            if best is None or sc<best[0]:best=(sc,'t',i,km,a,b)
        # signs: estimate with the inequalities that would become available
        for i in {k[0] for k in sgn}:
            vals=[s.val(sgn.get((i,e),[])[:12]) if (i,e) in sgn else v for e in(1,-1)];sc=s.score(v,vals)+.01
            if best is None or sc<best[0]:best=(sc,'s',i)
        if best is None:s.stuck=(v,z,dict(sig),dict(iv));return False
        s.cnt[best[1]]=s.cnt.get(best[1],0)+1
        if best[1]=='a':
            L=best[3];return all(s.child(ex,r,sig,iv,used|{best[2]},wt/len(L)) for r in L) if L else (setattr(s,'done',s.done+wt) or True)
        if best[1]=='t':
            _,_,i,km,a,b=best;k1,k2=iv[i];return s.child(ex,a,sig,{**iv,i:(k1,km)},used,wt/2) and s.child(ex,b,sig,{**iv,i:(km,k2)},used,wt/2)
        if best[1]=='s':
            i=best[2];return all(s.child(ex,[],{**sig,i:e},iv,used,wt/2) for e in(1,-1))
        _,_,key,row,c2,tag=best;us=used|{key};pre=[];m=len(c2)+1
        for p,q in c2:
            if not s.child(ex,pre+[(-p,-q)],sig,iv,used,wt/m):return False
            pre.append((p,q))
        return s.child(ex,pre+[row],sig,iv,us,wt/m)
def rat(v):
    r=round(v*1e10)
    if abs(v*1e10-r)<1e-4*max(1,abs(v)):return Fr(r,10**10)
    f=Fr(v).limit_denominator(2000);assert abs(float(f)-v)<1e-14,v
    return f
def solve_exact(R,obj,extra=None):
    """nonnegative? multipliers y with y*R = obj on the given support, by exact elimination with few pivots; returns list or None"""
    k=len(R);N=len(obj);M=[[R[j][c] for j in range(k)]+[obj[c]] for c in range(N)]
    if extra:M.append(extra)
    piv=[];row=0
    for col in range(k):
        p=None
        for i in range(row,len(M)):
            if M[i][col]!=0 and (p is None or abs(M[i][col].denominator)<abs(M[p][col].denominator)):p=i
        if p is None:continue
        M[row],M[p]=M[p],M[row];pv=M[row][col]
        if pv!=1:M[row]=[a/pv if a else a for a in M[row]]
        R0=M[row]
        for i in range(len(M)):
            if i!=row and M[i][col]!=0:
                f=M[i][col];M[i]=[a-f*c if c else a for a,c in zip(M[i],R0)]
        piv.append(col);row+=1
    if any(M[i][k]!=0 for i in range(row,len(M))):return None
    return M,piv
def exact(rows,n,N,T):
    """rows: list of (vector, rhs), all variables >= 0. True if they imply sum of the first n variables <= T (or are inconsistent)"""
    A=np.array([v for v,_ in rows]+list(-np.eye(N)));b=np.array([r for _,r in rows]+[0.]*N)
    sc=np.abs(A).max(axis=1);As=A/sc[:,None];bs=b/sc
    c=np.r_[-np.ones(n),np.zeros(N-n)]
    for meth in('highs-ds','highs','highs-ipm'):
        r=linprog(c,A_ub=As,b_ub=bs,bounds=(None,None),method=meth)
        inf_=r.status==2
        if inf_ or r.x is None:
            q=linprog(np.r_[np.zeros(N),1],A_ub=np.c_[As,-np.ones(len(bs))],b_ub=bs,bounds=[(None,None)]*N+[(0,None)],method=meth)
            if q.x is None:continue
            y=-q.ineqlin.marginals;inf_=True
        else:y=-r.ineqlin.marginals
        for tol in(1e-9,1e-7,1e-11):
            S=[i for i in range(len(y)) if y[i]>tol];R=[[rat(v) if v else Fr(0) for v in A[i]] for i in S];B=[rat(b[i]) for i in S]
            obj=[Fr(0)]*N if inf_ else [Fr(1)]*n+[Fr(0)]*(N-n)
            # scale row multipliers: y refers to scaled rows
            e=[rat(1.0) for _ in S]+[Fr(1)] if inf_ else None
            z=solve_exact(R,obj,e)
            if z is None:continue
            M,piv=z;k=len(S);sol=[Fr(0)]*k;ps=set(piv)
            for j in range(k):
                if j not in ps:sol[j]=Fr(float(y[S[j]]/sc[S[j]])).limit_denominator(10**6)
            for i,col in enumerate(piv):sol[col]=M[i][k]-sum(M[i][f]*sol[f] for f in range(k) if f not in ps and M[i][f])
            if min(sol,default=0)<0:continue
            assert all(sum(sol[j]*R[j][cc] for j in range(k))==obj[cc] for cc in range(N))
            val=sum(p*q for p,q in zip(sol,B))
            if (val<0) if inf_ else (val<=T):return True
    return False
UB=[Fr(1),None,Fr(1),Fr(3,4),Fr(1,2),Fr(1,2)]
def margin(rows,n,N,T,x,true=None):
    """certificate with slack: rounded multipliers y >= 0; what is missing in a coefficient is paid with the upper bound of the variable"""
    A=np.array([v for v,_ in rows]);b=np.array([r for _,r in rows]);sc=np.abs(A).max(axis=1);As=A/sc[:,None];bs=b/sc;m=len(b)
    ub=[1.]*n+[float(x)]*n+[1.]*n+[.75]*n+[.5]*(2*n)
    r=linprog(np.r_[-np.ones(n),np.zeros(N-n)],A_ub=As,b_ub=bs,bounds=list(zip([0]*N,ub)),method='highs');inf_=False
    if r.status==0:y=-r.ineqlin.marginals;obj=[1]*n+[0]*(N-n)
    else:
        q=linprog(np.r_[np.zeros(N),1],A_ub=np.c_[As,-np.ones(m)],b_ub=bs,bounds=list(zip([0]*N,ub))+[(None,None)],method='highs')
        if q.x is None:return False
        y=-q.ineqlin.marginals;obj=[0]*N;inf_=True
    if true is not None:b=np.array([r for _,r in true])
    val=Fr(0);co=[Fr(-o) for o in obj]
    for j in range(m):
        if y[j]<=1e-10:continue
        w=Fr(round(y[j]/sc[j]*10**9),10**9)
        if w<=0:continue
        val+=w*rat(b[j]);v=A[j]
        for k in np.nonzero(v)[0]:co[k]+=w*rat(v[k])
    for k in range(N):
        if co[k]<0:
            u=UB[k//n];val+=-co[k]*(x if u is None else u)
    return val<0 if inf_ else val<=T
class C12(S12):
    TT=None
    def leaf(s,v):
        s.nex+=1
        if v<-1e-7 and margin(s.stk,s.n,s.N,s.TT,Fr(round(s.x*6),6)):return True
        if exact(s.stk,s.n,s.N,s.TT):return True
        if margin(s.stk,s.n,s.N,s.TT,Fr(round(s.x*6),6)):return True
        if v<-1e-7:
            for e in(1e-7,1e-6,1e-5):        # certificate from a slightly relaxed system: more stable multipliers
                if margin([(a,b+e*np.abs(a).max()) for a,b in s.stk],s.n,s.N,s.TT,Fr(round(s.x*6),6),s.stk):return True
            return False
        s.fail.append((v,s.k));return False

import ctypes,subprocess
_h=os.path.dirname(os.path.abspath(__file__));_so=os.path.join(_h,'libflp.so')
if not os.path.exists(_so):subprocess.check_call(['g++','-O3','-march=native','-ffast-math','-shared','-fPIC','-o',_so,os.path.join(_h,'flp.cpp')])
_L=ctypes.CDLL(_so)
_d=ctypes.POINTER(ctypes.c_double)
_L.lp_new.restype=ctypes.c_void_p
for _f in('lp_push','lp_pop','lp_solve','lp_val','lp_level','lp_reset','lp_free'):getattr(_L,_f).argtypes=None
def _p(a):return a.ctypes.data_as(_d)
class NumRow:
    def __init__(s,o):s.o=o
    def getNumRow(s):return len(s.o.stk)
class FC(C12):
    """same search, faster linear programs (the result is checked exactly anyway)"""
    def start(s,TL=1e9):
        s.L=ctypes.c_void_p(_L.lp_new(s.N,s.n));s.h=NumRow(s);s.lev=[];s.stk=[];s._z=np.zeros(s.N);s._o=ctypes.c_double()
        s.push(list(s.rows));s.k=0;s.lv=0;s.nlp=0;s.stuck=None;s.t0=time.time();s.TL=TL;s.done=0.;s.dep=0;s.maxd=0;s.cnt={}
    def arr(s,rows):
        A=np.array([v for v,_ in rows]);b=np.array([r for _,r in rows],dtype=float);sc=np.abs(A).max(1);return A/sc[:,None],b/sc
    def push(s,rows):
        if not rows:return
        s.lev.append(len(s.stk));s.stk+=rows;A,b=s.arr(rows);_L.lp_push(s.L,_p(A),_p(b),len(b))
    def cut(s,m):
        while s.lev and s.lev[-1]>m:s.lev.pop()
        if len(s.stk)>m:
            assert s.lev[-1]==m;s.lev.pop();_L.lp_pop(s.L,len(s.lev));del s.stk[m:]
    def pop(s,k):
        if k:s.cut(len(s.stk)-k)
    def reload(s,st):
        L=s.lev+[len(s.stk)];_L.lp_reset(s.L);s.stk=[];s.lev=[]
        for a,b in zip(L,L[1:]):s.push(st[a:b])
    def slow(s):
        from scipy.optimize import linprog
        s.bad=getattr(s,'bad',0)+1;A,b=s.arr(s.stk)
        for e in(0,1e-10,1e-9,1e-8,1e-7):
            for meth in('highs-ds','highs-ipm'):
                r=linprog(np.r_[-np.ones(s.n),np.zeros(s.N-s.n)],A_ub=A,b_ub=b+e,bounds=(0,2),method=meth)
                if r.status==2:return -9.,None
                if r.status==0:return -r.fun-s.T,r.x
        raise RuntimeError('lp')
    def lp(s):
        s.nlp+=1;st=_L.lp_solve(s.L,_p(s._z),ctypes.byref(s._o))
        if st==0:return -9.,None
        if st==1:return s._o.value-s.T,s._z.copy()
        return s.slow()
    def val(s,rows):
        if not rows:return s.lp()[0]
        s.nlp+=1;A,b=s.arr(rows);st=_L.lp_val(s.L,_p(A),_p(b),len(b),ctypes.byref(s._o))
        if st==0:return -9.
        if st==1:return s._o.value-s.T
        s.push(rows);v=s.slow()[0];s.pop(len(rows));return v

CHOICE={265:(40,8)}          # graph: (branchings compared, exponent of the score), found by trial; no influence on correctness
class Part(FC):
    """a part of the search: after CAP cases the remaining nodes are not searched but returned as new parts"""
    CAP=2000
    def rec(s,ex,sig,iv,used,wt):
        if s.lv>=s.CAP:s.later.append((ex,sig,iv,used));return True
        return super().rec(ex,sig,iv,used,wt)
def job(a):
    """returns (closed, number of cases, cases without an exact certificate, new parts)"""
    key,n,x,T,es,D,node=a;t=Part(n,float(Fr(x)),float(Fr(T)),*split(es));t.TT=Fr(T)+D;t.EPS=max(2e-9,float(D)*.98);t.fail=[];t.hard=[];t.nex=0;t.later=[];t.w,t.PW=CHOICE.get(key,(10,2)) if n==7 else (10,2)
    t.start();r=False
    try:
        if node is None:r=t.rec([],{},dict(t.iv0),frozenset(),1.)
        else:t.push(list(node[0]));r=t.rec(*node,1.)
    except RuntimeError as e:print(key,e)
    _L.lp_free(t.L);return key,r,t.lv,len(t.hard),t.later
def run(jobs,say=None,state=None):
    """jobs: dict key -> (n,x,T,es,D). Parts are searched in parallel until none is left. state: file to continue after an interruption"""
    from multiprocessing import Pool
    import pickle
    res={k:[True,0,0] for k in jobs};todo=[(k,None) for k in reversed(list(jobs))];open_={k:1 for k in jobs};last=time.time()
    if state and os.path.exists(state):res,todo,open_=pickle.load(open(state,'rb'))
    with Pool(maxtasksperchild=20) as q:
        act=[];np_=os.cpu_count()
        while todo or act:
            while todo and len(act)<np_+1:k,node=todo.pop();act.append(((k,node),q.apply_async(job,((k,)+tuple(jobs[k])+(node,),))))
            for p in act:p[1].wait(.05)
            ready=[p for p in act if p[1].ready()];act=[p for p in act if all(p is not q_ for q_ in ready)]
            for p in ready:
                k,r,lv,hard,later=p[1].get();R=res[k];R[0]&=bool(r);R[1]+=lv;R[2]+=hard;open_[k]+=len(later)-1
                todo+=[(k,nd) for nd in later]
                if open_[k]==0 and say:say(k,R)
            if time.time()-last>120:
                last=time.time();print('  ... cases',sum(r[1] for r in res.values()),'parts waiting',len(todo),flush=True)
                if state:pickle.dump((res,todo+[p[0] for p in act],open_),open(state+'.tmp','wb'));os.replace(state+'.tmp',state)
    return res
def complete(d):
    C=CovO(d['n'])
    for a in range(d['n']):
        for b in range(a):C.S.add_clause([-C.v(0,a,b)])          # numbers follow the order in x (no loss: all renumberings are blocked)
    for es in d['basic']+d['open']:C.block([tuple(e) for e in es])
    return not C.S.solve()
if __name__=='__main__':
    sys.setrecursionlimit(20000);G=json.load(open(os.path.join(_h,'graphs.json')))
    show=lambda k,r:print(k,'closed' if r[0] else 'open','cases',r[1],'not verified exactly',r[2],flush=True)
    if sys.argv[1]=='6':
        for k,nm in(('6_70_41','Theorem 13'),('6_4_3','Theorem 14')):
            d=G[k];R=run({i:(6,d['x'],d['T'],es,Fr(0)) for i,es in enumerate(d['basic']+d['open'])}).values()
            print(nm,'graphs',len(R),'closed',sum(r[0] for r in R),'cases',sum(r[1] for r in R),'not verified exactly',sum(r[2] for r in R),'| list complete:',complete(d),flush=True)
    else:
        d=G['7_3_2']
        if sys.argv[2]=='list':print('list complete:',complete(d));sys.exit()
        D=Fr(sys.argv[2]);L=d['basic']+d['open'];ids=[int(a) for a in sys.argv[3:]] or range(len(L))
        R=run({i:(7,d['x'],d['T'],L[i],D) for i in ids},show,'seven_%s.state'%sys.argv[2].replace('/','_')).values()
        print('graphs',len(R),'closed',sum(r[0] for r in R),'cases',sum(r[1] for r in R),'not verified exactly',sum(r[2] for r in R),flush=True)
        if len(ids)==len(L):print('list complete:',complete(d))
