"""Case check for Theorems 13 and 14 (six squares in a rectangle).
    python3 six.py            checks both theorems from the stored lists of graphs (about ten minutes on two cores)
    python3 six.py find       computes the lists again
Theorem 13: x = 70/41, total <= 3.   Theorem 14: x = 4/3, total <= 8/3.
Needs numpy, scipy and python-sat. The linear programs are in floating point and only choose the case splits. Every final case is
checked with exact fractions: a combination of the inequalities, with multipliers >= 0, gives the bound. A SAT solver decides that
the list of graphs is complete. The inequalities are explained in PROOF.md, section 7A; lemmas.py checks their constants exactly.
Variables: side s, b = s - s/u with u = cos t + sin t, and the centre (X, Y) of every square."""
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
    if r==6:return {4/3:8/3}.get(x,3.)   # used for seven squares only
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
SF=[(.1,.1,1.7,.046,.051),(.2,.2,1.5,.103,.102),(1/3,1/3,1.2,.15,.172),(1/3,1/3,1.7,.34,.172),(.5,1/3,1.2,.27,.172),(.1,1/3,1.7,.046,.172),(.2,1/3,4/3,.075,.172)]
LAM=[(0,1.),(.5,2.),(1,3.),(1.5,4.),(2,6.3),(3,12.4)]
CV=[(0,[(0,0),(.2,.0204),(.5,.078),(1,.1961)]),(.1,[(.1,0),(.3,.0159),(.75,.0969)]),(.2,[(.2,0),(.5,.0256),(1,.1159)]),(.4,[(.4,0),(.75,.0254)])]
CI=[(.2,.2088),(.35,.4084),(.45,.6268)]
PR=[(.02,.0201),(.05,.0501),(.1,.1002),(.2,.2028),(.3,.358),(.35,.4882),(.4,.72),(.45,1.363)]
K3=[(3/50,1/3),(3/40,21/50),(23/250,1/2),(1/8,2/3),(4/25,4/5),(27/100,None)]
def comb(*ts):
    r={}
    for t,d in ts:
        for i,v in d.items():r[i]=r.get(i,0)+t*v
    return r
class T8:
    """variables: s, b, X, Y (n each) and the constant is key None. an expression is a dict"""
    def __init__(s,m,X,Y):
        s.m=m;n=s.n=m.n;WX,WY=set(X),set(Y)
        dbl={(a,b) for (a,b) in WX if (a,b) in WY or (b,a) in WY}|{(a,b) for (a,b) in WY if (a,b) in WX or (b,a) in WX}
        SX=(WX-dbl);SY=(WY-dbl);s.dbl=dbl
        A=[np.r_[v,np.zeros(2*n)] for v in m.A];b=list(m.b)
        def le(d):   # expression <= 0
            v=np.zeros(4*n)
            for i,t in d.items():
                if i is not None:v[i]+=t
            return v,-float(d.get(None,0))
        base=[];ine=[];sh=[]
        S=lambda i:{i:1};Bt=lambda i:{n+i:1}
        for ax,W,SE,SV,L,H in((0,WX,SX,SY,m.x,1.),(1,WY,SY,SX,1.,m.x)):
            P=lambda i:{(2+ax)*n+i:1};one=lambda c:{None:c}
            for i in range(n):
                for t in(0,.1,.2,.3,.4):
                    hb={i:.5-t*t/2,n+i:.5+t};base+=[comb((1,hb),(-1,P(i))),comb((1,hb),(1,P(i)),(-1,one(L)))]
            for p,q in W:base.append(comb((.5,S(p)),(.5,S(q)),(-.5,Bt(p)),(-.5,Bt(q)),(1,P(p)),(-1,P(q))))
            # neighbour variants: (size, inner edge position measured from its own wall)
            def var(a,left):
                al=comb((1,S(a)),(-1,Bt(a)));pos=P(a) if left else comb((1,one(L)),(-1,P(a)))
                return [(al,comb((1,pos),(.5,al))),(S(a),S(a))]
            def C(B,left):return P(B) if left else comb((1,one(L)),(-1,P(B)))
            gap=lambda al,U:comb((1,one(H)),(-1,al),*([(-1,S(U))] if U is not None else []))
            for (p,q) in SE:
                for A_,B,left in((p,q,True),(q,p,False)):
                    for al,ed in var(A_,left):
                        need=lambda extra:comb((1,ed),(-1,C(B,left)),(.5,S(B)),*extra)   # ed + B/2 + extra <= C
                        ine.append((need([]),[comb((1,gap(al,None)),(-.5,S(B)))],'O'))
                        for up in(1,0):
                            Us=[None]+[u for u in range(n) if ((A_,u) in SV if up else (u,A_) in SV)];Ds=[None]+[d for d in range(n) if ((B,d) in SV if up else (d,B) in SV)]
                            for U in Us:
                                for D in Ds:
                                    if U==B or D==A_:continue
                                    w=gap(al,U);k=gap(al,D)
                                    ine.append((need([]),[comb((1,w),(-1/3,S(B))),comb((1,k),(-.45,S(B))),comb((1,al),(-1.7,S(B)))],'S'))
                                    for wc,kc,R,lw,lk in SF:
                                        c0=[comb((1,w),(-wc,S(B))),comb((1,al),(-R,S(B)))]
                                        ine.append((need([(.5,Bt(B)),(-lw,w)]),c0+[k],'T'))
                                        ine.append((need([(.5,Bt(B)),(-lw,w),(-lk,k)]),c0+[comb((1,k),(-kc,S(B))),comb((-1,k))],'T'))
            PV=lambda i:{(3-ax)*n+i:1}
            for (p,q) in W:
                for et,ze in PR:
                    dy=comb((1,PV(q)),(-1,PV(p)));lim=comb((-et,S(p)),(-et,S(q)))
                    ine.append((comb((1,P(p)),(-1,P(q)),(.5,S(p)),(.5,S(q)),(-ze,Bt(p)),(-ze,Bt(q))),[comb((1,dy),(1,lim)),comb((-1,dy),(1,lim))],'pair'))
                for A_,B,left in((p,q,True),(q,p,False)):
                    al,ed=var(A_,left)[0]
                    lo=comb((1,PV(A_)),(-.5,al));hi=comb((1,PV(A_)),(.5,al))   # heights covered by the inner square of A_
                    below=comb((1,PV(B)),(-1,lo));above=comb((1,hi),(-1,PV(B)))  # how far A_ reaches below / above the centre height of B
                    need=lambda extra:comb((1,ed),(-1,C(B,left)),(.5,S(B)),*extra)
                    for dl,L2 in CV:
                        co=[comb((dl,S(B)),(-1,below)),comb((dl,S(B)),(-1,above))]
                        for ka,nu in L2:ine.append((need([(ka,Bt(B)),(-nu,S(B))]),co,'cov'))
                    for et,ze in PR:
                        ine.append((need([(-ze,Bt(B))]),[comb((-1,below),(-et,S(B))),comb((-1,above),(-et,S(B)))],'near'))
                    for eta,sl in CI:
                        for e in(comb((-1,below)),comb((-1,above))):   # e = distance from the centre height to A_
                            ine.append((need([(-sl,e)]),[comb((-1,e)),comb((1,e),(-eta,S(B)))],'cir'))
            for O in range(n):
                Ls=[a for a,b_ in SE if b_==O];Rs=[b_ for a,b_ in SE if a==O]
                for NB,left in((Ls,True),(Rs,False)):
                    for a in NB:
                        for a2 in NB:
                            if (a,a2) in SV:
                                for al,ed in var(a,left):
                                    for al2,ed2 in var(a2,left):
                                        ine.append((comb((.5,ed),(.5,ed2),(-1,C(O,left)),(.5,S(O)),(-.5,gap(al,None)),(.5,al2)),[comb((1,al),(-1.293,S(O))),comb((1,al2),(-1.293,S(O)))],'P'))
                for a in Ls:
                    for r in Rs:
                        for al,ed in var(a,True):
                            for ar,er in var(r,False):
                                e=comb((1,one(2*H)),(-1,al),(-1,ar),(-1,S(O)))
                                tot=comb((1,ed),(1,er),(1,S(O)),(-1,one(L)))
                                ine.append((tot,[e],'c0'))
                                for k,E in K3:ine.append((comb((1,tot),(-k,e)),([comb((1,e),(-E,S(O)))] if E else [])+[comb((-1,e))],'c3'))
                                for d in range(n):
                                    if d in(a,r):continue
                                    if (O,d) in SV or (d,O) in SV:
                                        ine.append((comb((1,tot),(-.5,Bt(O)),(-.5,gap(S(O),d))),[comb((1,e),(-1,S(d))),comb((1,gap(al,None)),(-1,S(O))),comb((1,gap(ar,None)),(-1,S(O)))],'c4'))
            # shift: a below b in the other axis -> sideways shift in this axis
            other=WY if ax==0 else WX
            for a,b_ in other:
                alt=[]
                if (a,b_) in W or (b_,a) in W:dirs=[(a,b_)] if (a,b_) in W else [(b_,a)]
                else:dirs=[(a,b_),(b_,a)]
                for l,r in dirs:alt.append([le(comb((1,P(l)),(-1,P(r)),(lam+.5,Bt(a)),(lam+.5,Bt(b_)),(-mu,gap(S(a),b_)))) for lam,mu in LAM])
                if len(alt)==1:
                    for v,r in alt[0]:A.append(v);b.append(r)
                else:sh.append(alt)
        for d in base:v,r=le(d);A.append(v);b.append(r)
        s.A=np.array(A);s.b=np.array(b);seen=set();s.ine=[]
        for d,co,tag in ine:
            v,r=le(d);cc=[le(c) for c in co];key=(v.tobytes(),round(r,12),tuple((c.tobytes(),round(q,12)) for c,q in cc))
            if key in seen:continue
            seen.add(key);s.ine.append((v,r,cc,tag))
        s.sh=sh;s.obj=np.r_[-np.ones(n),np.zeros(3*n)]
        s.IV=np.array([i[0] for i in s.ine]) if s.ine else np.zeros((0,4*n));s.IR=np.array([i[1] for i in s.ine])
    def solve(s,ex):
        A=np.vstack([s.A]+[e[0][None] for e in ex]);b=np.r_[s.b,[e[1] for e in ex]]
        r=linprog(s.obj,A_ub=A,b_ub=b,bounds=[(0,1)]*s.n+[(0,.3)]*s.n+[(0,2)]*(2*s.n),method='highs')
        if r.status==2:return -9.,None
        if r.status!=0:raise RuntimeError(r.status)
        return -r.fun-s.m.T,r.x
    def run(s,mx,w=30):
        s.k=0;s.lv=0;s.mx=mx;s.w=w;s.stuck=None;return s.rec([],frozenset())
    def score(s,v,val):return (sum((max(x,0)/v)**2 for x in val if x>1e-7),)
    def rec(s,ex,used):
        s.k+=1
        if s.k>s.mx:s.stuck=('limit',);return False
        v,z=s.solve(ex)
        if v<=1e-7:s.lv+=1;return True
        key=lambda p,q:(p.tobytes(),round(q,12));kn=set(key(e[0],e[1]) for e in ex);cand=[]
        g=s.IV@z-s.IR
        for ii in np.nonzero(g>1e-7)[0]:
            if ii in used:continue
            co=s.ine[ii][2];c2=[j for j in range(len(co)) if key(*co[j]) not in kn]
            cand.append((sum(co[j][0]@z>co[j][1]+1e-7 for j in c2),len(c2),-g[ii],ii,c2))
        cand.sort(key=lambda t:t[:4])
        free=[c for c in cand if c[1]==0]     # conditions known: add at once
        if free:
            rows=[(s.ine[c[3]][0],s.ine[c[3]][1]) for c in free[:15]]
            s.k-=1;return s.rec(ex+rows,used|{c[3] for c in free[:15]})
        bs=None
        for k,alt in enumerate(s.sh):
            if ('sh',k) in used:continue
            if min(max(p@z-r for p,r in rows) for rows in alt)<=1e-7:continue
            val=[s.solve(ex+rows)[0] for rows in alt];sc=s.score(v,val)
            if bs is None or sc<bs[0]:bs=(sc,k)
        best=None
        for uns,_,_,ii,c2 in cand[:s.w]:
            vec,r,co,_=s.ine[ii];val=[s.solve(ex+[(co[j][0],co[j][1]) for j in c2]+[(vec,r)])[0]];pre=[]
            for j in c2:
                p,q=co[j];val.append(s.solve(ex+pre+[(-p+0.,-q)])[0]);pre.append((p,q))
            sc=s.score(v,val)
            if best is None or sc<best[0]:best=(sc,ii,c2)
        if best is None and bs is None:s.stuck=(v,z);return False
        if best is None or (bs is not None and bs[0]<best[0]):
            us=used|{('sh',bs[1])};return all(s.rec(ex+rows,us) for rows in s.sh[bs[1]])
        _,ii,c2=best;vec,r,co,_=s.ine[ii];us=used|{ii};pre=[]
        for j in c2:
            p,q=co[j]
            if not s.rec(ex+pre+[(-p+0.,-q)],us):return False
            pre.append((p,q))
        return s.rec(ex+pre+[(vec,r)],us)

def fr(v):return Fr(float(v)).limit_denominator(10**6)
def exact_leaf(t,ex,T):
    n=t.n;N=4*n;A=np.vstack([t.A]+[e[0][None] for e in ex]+[-np.eye(N)]);b=np.r_[t.b,[e[1] for e in ex],np.zeros(N)]
    _,I=np.unique(np.round(np.c_[A,b],11),axis=0,return_index=True);A=A[I];b=b[I]
    for attempt in range(3):
        meth=('highs-ds','highs-ipm','highs')[attempt]
        r=linprog(t.obj,A_ub=A,b_ub=b,bounds=(None,None),method=meth)
        if r.status==2 or r.x is None:
            q=linprog(np.r_[np.zeros(N),1],A_ub=np.c_[A,-np.ones(len(b))],b_ub=b,bounds=[(None,None)]*N+[(0,None)],method=meth);y=-q.ineqlin.marginals;obj=[Fr(0)]*N;tgt=None
        else:y=-r.ineqlin.marginals;obj=[Fr(1)]*n+[Fr(0)]*(3*n);tgt=T
        S=[i for i in range(len(y)) if y[i]>1e-9];R=[[fr(v) for v in A[i]] for i in S];B=[fr(b[i]) for i in S];k=len(S)
        M=[[R[j][c] for j in range(k)]+[obj[c]] for c in range(N)]
        if tgt is None:M.append([Fr(1)]*k+[Fr(1)])
        piv=[];row=0
        for col in range(k):
            p=next((i for i in range(row,len(M)) if M[i][col]!=0),None)
            if p is None:continue
            M[row],M[p]=M[p],M[row];pv=M[row][col];M[row]=[a/pv for a in M[row]]
            for i in range(len(M)):
                if i!=row and M[i][col]!=0:
                    f=M[i][col];M[i]=[a-f*c if c else a for a,c in zip(M[i],M[row])]
            piv.append(col);row+=1
        if any(M[i][k]!=0 for i in range(row,len(M))):continue
        sol=[Fr(0)]*k
        for c in range(k):
            if c not in piv:sol[c]=Fr(float(y[S[c]])).limit_denominator(10**4)
        for i,c in enumerate(piv):sol[c]=M[i][k]-sum(M[i][f]*sol[f] for f in range(k) if f not in piv)
        if k and min(sol)<0:continue
        if not all(sum(sol[j]*R[j][c] for j in range(k))==obj[c] for c in range(N)):continue
        val=sum(p*q for p,q in zip(sol,B))
        if (val<=tgt if tgt is not None else val<0):return True
    return False
class C8(T8):
    def rec(s,ex,used):
        if s.k<s.mx:
            v,z=s.solve(ex)
            if v<=1e-7:
                s.k+=1;s.lv+=1
                if not exact_leaf(s,ex,s.TT):s.bad.append(v)
                return True
        return super().rec(ex,used)

POINTS=[('Theorem 13',Fr(70,41),Fr(3),'six_graphs_13.json'),('Theorem 14',Fr(4,3),Fr(8,3),'six_graphs_14.json')]
HERE=os.path.dirname(os.path.abspath(__file__))
def block_exact(C,es):
    n=C.n;off=[C.v(ax,a,b) for ax in(0,1) for a in range(n) for b in range(n) if a!=b]
    for o in C.orbit(es).tolist():
        so=set(o);C.S.add_clause([-l for l in o]+[l for l in off if l not in so])
def find(m):
    """basic: graphs whose basic inequalities give the bound. rest: all other complete relation sets, up to symmetry"""
    C=CovO(m.n);basic=[];rest=[]
    while True:
        es=C.model()
        if es is None:return basic,rest
        v,z,u=m.lp(*split(es))
        if v>1e-7:rest.append(es);block_exact(C,es);continue
        cur=[e for e in es if u is None or e in u]
        if m.lp(*split(cur))[0]>1e-7:cur=es
        for e in cur[:]:
            t=[f for f in cur if f!=e]
            if m.lp(*split(t))[0]<=1e-7:cur=t
        C.block(cur);basic.append(cur)
def job(a):
    x,T,es,kind=a;m=M(6,float(x),float(T));t=C8(m,*split(es));t.TT=T;t.bad=[]
    if kind==0:return T8.solve(t,[])[0]<=1e-7 and exact_leaf(t,[],T),1,0    # uses the basic inequalities only
    r=t.run(3000);return r,t.lv,len(t.bad)
if __name__=='__main__':
    from multiprocessing import Pool
    for name,x,T,f in POINTS:
        f=os.path.join(HERE,f)
        if sys.argv[1:]==['find']:
            b,r=find(M(6,float(x),float(T)));json.dump({'basic':b,'rest':r},open(f,'w'),separators=(',',':'));print(name,len(b),len(r));continue
        d=json.load(open(f));b,r=[[[tuple(e) for e in es] for es in d[k]] for k in('basic','rest')]
        with Pool() as q:
            R0=q.map(job,[(x,T,es,0) for es in b]);R=q.map(job,[(x,T,es,1) for es in r],chunksize=1)
        print(name,': basic graphs',len(b),'failures',sum(not a[0] for a in R0),'| other graphs',len(r),'open',sum(not a[0] for a in R),'cases',sum(a[1] for a in R),'exact failures',sum(a[2] for a in R),flush=True)
        C=CovO(6)
        for es in b:C.block(es)
        for es in r:block_exact(C,es)
        print(name,': the list of graphs is complete:',C.model() is None,flush=True)
