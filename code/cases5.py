"""Writes lean/Stanley/Pat5a.lean to Pat5d.lean: for each of the fourteen graphs of table5.py and each of three ranges of x, a proof
that the graph cannot beat the claimed value. A linear program (floating point) chooses the case splits and the inequalities; Lean
checks the result, so nothing here has to be trusted.
Usage: python3 cases5.py output_directory      (needs numpy and scipy, takes less than a minute)"""
import itertools, os, sys
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from multiprocessing import Pool
PATS = [
    ([(0, 1), (1, 2), (2, 3), (3, 4)], []),
    ([(0, 2), (1, 2), (2, 3), (3, 4)], [(0, 1)]),
    ([(1, 2), (2, 3), (3, 4)], [(0, 2)]),
    ([(1, 3), (3, 4)], [(0, 1), (1, 2)]),
    ([(2, 3), (3, 4)], [(0, 3), (1, 0)]),
    ([], [(0, 4), (1, 2), (3, 0)]),
    ([(2, 3), (3, 4)], [(1, 3), (3, 0)]),
    ([], [(0, 1), (1, 2), (2, 3)]),
    ([(0, 4), (1, 0), (1, 3), (2, 0), (2, 3), (3, 4)], [(0, 3), (1, 2)]),
    ([(0, 4), (1, 0), (1, 3), (2, 3), (3, 4)], [(0, 2), (0, 3), (1, 2)]),
    ([(1, 3), (2, 3), (3, 0), (3, 4)], [(0, 4), (1, 2)]),
    ([(1, 3), (2, 3), (3, 4)], [(0, 3), (0, 4), (1, 2)]),
    ([(0, 1), (1, 4), (2, 3), (3, 4)], [(0, 2), (0, 3), (1, 2), (1, 3)]),
    ([(2, 3), (3, 4)], [(0, 3), (0, 4), (1, 2), (1, 3)]),
]
def U(d,x=0):
    v=[Fr(0)]*11
    for i,t in d.items(): v[i]+=Fr(t)
    v[10]+=Fr(x);return tuple(v)
def add(*ps):
    r={}
    for p in ps:
        for i,t in p.items(): r[i]=r.get(i,0)+Fr(t)
    return r
def lin(v,q=0): # lean text of linear form (s only + const)
    out=[]
    for i in range(5):
        if v[i]!=0: out.append(f"{'+' if v[i]>0 else '-'} {abs(v[i])} * (S {i}).s".replace(' 1 * ',' '))
    return ' '.join(out).lstrip('+ ') or '0'
def fr(q): return f"({q})" if Fr(q).denominator!=1 or q<0 else str(q)
INT=[(Fr(3,2),Fr(5,3)),(Fr(4,3),Fr(3,2)),(Fr(6,5),Fr(4,3))]
C4=[(Fr(2,3),1),(Fr(2,3),1),(2,0)];C3=[(2,0),(Fr(1,2),1),(Fr(1,2),1)]
TG=[(1,1),(2,Fr(1,3)),(2,Fr(1,3))]
SF=[('1',Fr(1,2),Fr(1,2),Fr(6,5),Fr(1,3),Fr(1,3)),('2',Fr(1,5),Fr(1,5),Fr(4,3),Fr(3,20),Fr(3,25))] # name,wc,kc,R,lw,lk
def paths(E):
    S=set(E);out=[list(e) for e in E];f=out[:]
    while f:
        f=[p+[k] for p in f for k in range(5) if (p[-1],k) in S];out+=f
    return out
class G:
    def __init__(s,X,Y,I):
        s.X=X;s.Y=Y;s.I=I;SX=set(X);SY=set(Y)
        F=[]
        lo,hi=INT[I]
        F.append((U({},-1),-lo,'h1'));F.append((U({},1),hi,'h2'))
        c4=C4[I];c3=C3[I]
        for i in range(5):
            F.append((U({i:1}),Fr(1),f's_le_one (iS {i})'));F.append((U({i:-1}),Fr(0),f'(S {i}).s_pos.le'));F.append((U({5+i:-1}),Fr(0),f'Stanley.b0 (S {i})'))
            for n,(c0,c1) in (('.1',(0,Fr(293,1000))),('.2.1',(Fr(1,4),0)),('.2.2.1',(Fr(9,25),Fr(-1,5))),('.2.2.2.1',(Fr(1,2),Fr(-414,1000))),('.2.2.2.2.1',(Fr(4,25),Fr(1,5))),('.2.2.2.2.2',(Fr(9,100),Fr(2,5)))):
                F.append((U({5+i:1,i:-c1}),Fr(c0),f'(b_tan6 (iS {i})){n}'))
            F.append((U({j:1 for j in range(5) if j!=i},-c4[1]),Fr(c4[0]),f'hz.q {i}'))
        for a,b in itertools.combinations(range(5),2):
            F.append((U({j:1 for j in range(5) if j not in(a,b)},-c3[1]),Fr(c3[0]),f'hz.t {a} {b} (by decide)'))
        for a,b,c in itertools.combinations(range(5),3):
            F.append((U({j:1 for j in range(5) if j not in(a,b,c)},-1),Fr(0),f'hz.p {a} {b} {c} (by decide)'))
        for ax,E in(('X',X),('Y',Y)):
            for p in paths(E):
                v={i:1 for i in p}
                for i in p[1:-1]:v[5+i]=-1
                ed=' '.join(f'{ax.lower()}{p[i]}{p[i+1]}' for i in range(len(p)-1))
                F.append((U(v,-1 if ax=='X' else 0),Fr(0 if ax=='X' else 1),f'{ax}{len(p)} (iS {p[0]}) (iS {p[-1]}) {ed}'))
            for a,b in E:
                for t in(20,10,5,Fr(10,3),Fr(5,2)):  # 1/t values
                    tt=1/Fr(t)
                    for m,d,nm in((b,a,'u'),(a,b,'d')):
                        F.append((U({5+m:1,m:t-tt/2,d:t},-t if ax=='X' else 0),Fr(0) if ax=='X' else Fr(t),f't{ax.lower()}{nm} (iS {a}) (iS {b}) (t := {tt}) (by norm_num) {ax.lower()}{a}{b}'))
        s.F=F
        # conditional inequalities: (vec,rhs,conds[(vec,rhs)],leanterm with {0},{1}.. for cond hyps)
        ine=[]
        def c(d,q): return (U(d),Fr(q))
        def sides(m,nb,left):
            o=[]
            for n in nb:
                e=f'x{n}{m}' if left else f'x{m}{n}'; pre='l' if left else 'r'; ar=f'(iS {n}) (iS {m})'
                o.append(({n:1,5+m:Fr(-1,2)},0,[],f'({pre}F (iS {n}) {e})','1','F'))
                o.append(({n:1},0,[c({n:-1,m:Fr(-1,2)},-1)],f'({pre}O {ar} {e} (by linarith only [@0]))','1','O'))
                for up in(1,0):
                    Us=[u for u in range(5) if ((n,u) in SY if up else (u,n) in SY)]
                    Ds=[d for d in range(5) if ((m,d) in SY if up else (d,m) in SY)]
                    for u in Us:
                        for d in Ds:
                            ys=f'y{n}{u} y{m}{d}' if up else f'y{u}{n} y{d}{m}'; su='u' if up else 'd'
                            ar4=f'(iS {n}) (iS {m}) (iS {u}) (iS {d}) {e} {ys}'
                            o.append(({n:1},0,[c(add({n:-1},{u:-1},{m:Fr(-1,3)}),-1),c(add({n:-1},{d:-1},{m:Fr(-1,3)}),-1),c({n:1,m:Fr(-4,3)},0)],f'({pre}S{su} {ar4} (by linarith only [@2]) (by linarith only [@0]) (by linarith only [@1]))','1','S'))
                            for nm,wc,kc,R,lw,lk in SF:
                                c0=[c(add({n:-1},{u:-1},{m:-wc}),-1),c({n:1,m:-R},0)]
                                o.append((add({n:1,5+m:Fr(1,2)},{n:lw+lk,u:lw},{d:lk}),lw+lk,c0+[c(add({n:-1},{d:-1},{m:-kc}),-1),c(add({n:1},{d:1}),1)],f'({pre}T{nm}{su} {ar4} (by linarith only [@0]) (by linarith only [@1]) (by linarith only [@2]) (by linarith only [@3]))','1','T'))
                                o.append((add({n:1,5+m:Fr(1,2)},{n:lw,u:lw}),lw,c0+[c(add({n:-1},{d:-1}),-1)],f'({pre}Z{nm}{su} {ar4} (by linarith only [@0]) (by linarith only [@1]) (by linarith only [@2]))','1','T'))
            for a,b in SY:
                if a in nb and b in nb:
                    ex=f'x{a}{m} x{b}{m}' if left else f'x{m}{a} x{m}{b}'; pre='l' if left else 'r'
                    o.append(({a:1,b:1},Fr(1,2),[c({a:1,m:Fr(-1293,1000)},0),c({b:1,m:Fr(-1293,1000)},0)],f'({pre}P (iS {m}) (iS {a}) (iS {b}) {ex} y{a}{b} (by linarith only [@0]) (by linarith only [@1]))','2','P'))
            return o
        def shift(t,k,n):
            for j in reversed(range(n)): t=t.replace(f'@{j}',f'#{j+k}')
            return t.replace('#','@')
        for m in range(5):
            L=[i for i in range(5) if (i,m) in SX];R=[i for i in range(5) if (m,i) in SX]
            if not L or not R:continue
            for a in sides(m,L,True):
                for b in sides(m,R,False):
                    if a[5]=='T' and b[5]!='F' or b[5]=='T' and a[5]!='F':continue
                    if a[5]=='F' and b[5]=='F':continue
                    cb={('1','1'):'comb',('2','1'):'combL',('1','2'):'combR',('2','2'):'combLR'}[a[4],b[4]]
                    ine.append((U(add({m:1},a[0],b[0]),-1),Fr(a[1])+Fr(b[1]),a[2]+b[2],f'{cb} {a[3]} {shift(b[3],len(a[2]),len(b[2]))}'))
            for a in L:
                for o in R:
                    ine.append((U({a:1,m:1,o:1},-1),Fr(0),[c({a:-1,o:-1,m:-1},-2)],f'conf0 (iS {a}) (iS {m}) (iS {o}) x{a}{m} x{m}{o} (by linarith only [@0])'))
                    for d in range(5):
                        for nm,e in(('up',(m,d)),('dn',(d,m))):
                            if e in SY:
                                ine.append((U(add({a:1,m:1,o:1},{m:Fr(1,2),d:Fr(1,2),5+m:Fr(-1,2)}),-1),Fr(1,2),[c(add({a:-1,o:-1,m:-1},{d:-1}),-2),c({a:-1,m:-1},-1),c({o:-1,m:-1},-1)],
                                    f'conf_{nm} (iS {a}) (iS {m}) (iS {o}) (iS {d}) x{a}{m} x{m}{o} y{e[0]}{e[1]} (by linarith only [@0]) (by linarith only [@1]) (by linarith only [@2])'))
        for fx in(0,1):
            for fy in(0,1):
                rx=lambda p,q:(q,p) if fx else (p,q); ry=lambda p,q:(q,p) if fy else (p,q)
                for a,b,cc,d in itertools.permutations(range(5),4):
                    o=10-a-b-cc-d
                    xs=[rx(a,cc),rx(b,d),rx(b,cc),rx(cc,o),rx(d,o)];ys=[ry(a,b),ry(cc,d)]
                    if not all(e in SX for e in xs) or not all(e in SY for e in ys):continue
                    co=[c({a:-1,b:-1,cc:-1-Fr(4,25),d:-1},-2),c({b:-1,cc:-1},-1),c({a:-1,d:-1,cc:Fr(-1,2)},-1),c({a:-1,b:-1,d:Fr(-2,5)},-1),c({a:-1,b:-1,cc:Fr(-2,5)},-1),c({a:1,cc:Fr(-6,5)},0),c({b:1,d:Fr(-6,5)},0),c({o:-1,cc:-1},-1),c({b:-1,cc:-1,d:-1,o:-1},-2)]
                    nm='corner'+('x' if fx else '')+('y' if fy else '')
                    ine.append((U({i:1 for i in range(5)},-1),Fr(1),co,f'{nm} '+' '.join(f'(iS {i})' for i in(a,b,cc,d,o))+' '+' '.join(f'y{p}{q}' for p,q in ys)+' '+' '.join(f'x{p}{q}' for p,q in xs)+''.join(f' (by linarith only [@{j}])' for j in range(9))))
        s.ine=ine
        s.fa=np.array([[float(t) for t in f[0]] for f in F]);s.fb=np.array([float(f[1]) for f in F])
        s.obj=np.array([-1.]*5+[0]*5+[float(TG[I][1])]);s.c0=float(TG[I][0])
        s.fine=[(np.array([float(t) for t in v]),float(r),[(np.array([float(t) for t in p]),float(q)) for p,q in co]) for v,r,co,_ in ine]
    def solve(s,ex):
        A=np.vstack([s.fa]+[np.array([[float(t) for t in e[0]]]) for e in ex]);b=np.r_[s.fb,[float(e[1]) for e in ex]]
        r=linprog(s.obj,A_ub=A,b_ub=b,bounds=(None,None),method='highs')
        if r.status==2:return -9.,None,None
        assert r.status==0,r.status
        return -r.fun-s.c0,r.x,r.ineqlin.marginals
    def leaf(s,ex,mg):
        if mg is None: # infeasible: phase 1
            n=len(s.fa)+len(ex);A=np.vstack([s.fa]+[np.array([[float(t) for t in e[0]]]) for e in ex]);b=np.r_[s.fb,[float(e[1]) for e in ex]]
            r=linprog([0]*11+[1],A_ub=np.hstack([A,-np.ones((n,1))]),b_ub=b,bounds=(None,None),method='highs');mg=r.ineqlin.marginals;T=[]
        else:T=['hT']
        nf=len(s.F);nm=T+[(s.F[i][2] if i<nf else ex[i-nf][2]) for i in range(len(mg)) if mg[i]<-1e-10]
        return 'linarith only ['+', '.join(nm)+']'
    def run(s,maxn,width=6):
        s.n=0;s.lv=0;s.maxn=maxn;s.w=width;s.cnt=0
        return s.rec([],frozenset(),0)
    def rec(s,ex,used,ind):
        s.n+=1
        if s.n>s.maxn:return None
        v,z,mg=s.solve(ex);P='  '*ind
        if v<=1e-9: s.lv+=1;return [P+s.leaf(ex,mg)]
        kn={(e[0],e[1]):e[2] for e in ex}
        cand=[]
        for ii,(vec,r,co) in enumerate(s.fine):
            if ii in used:continue
            g=vec@z-r
            if g<=1e-7:continue
            c2=[j for j in range(len(co)) if s.ine[ii][2][j] not in kn]
            cand.append((sum(co[j][0]@z>co[j][1]+1e-7 for j in c2),len(c2),-g,ii,c2))
        if not cand:return None
        cand.sort(key=lambda t:t[:4]);best=None
        for uns,_,_,ii,c2 in cand[:s.w]:
            vec,r,co,term=s.ine[ii];sv=s.solve(ex+[(vec,r,'')])[0];op=int(sv>1e-9);mx=max(sv,0);pre=[];ch=[]
            for j in c2:
                p,q=co[j];neg=(tuple(-t for t in p),-q);cv=s.solve(ex+pre+[(neg[0],neg[1],'')])[0];op+=cv>1e-9;mx+=max(cv,0);pre.append((p,q,''));ch.append(j)
            sc=(op,mx)
            if best is None or sc<best[0]:best=(sc,ii,ch)
        _,ii,ch=best;vec,r,co,term=s.ine[ii];us=used|{ii};out=[];pre=[]
        for j in ch:
            p,q=co[j];s.cnt+=1;h=f'k{s.cnt}'
            out.append(P+f'rcases le_total ({lin(p)}) {fr(q)} with {h} | {h}')
            t=s.rec(ex+pre+[(tuple(-t for t in p),-q,h)],us,ind+1)
            if t is None:return None
            out+= [P+'swap']+[P+'· '+t[0].lstrip()]+t[1:]
            pre.append((p,q,h));kn[p,q]=h
        s.cnt+=1;h=f'k{s.cnt}'
        for j in range(len(co)): term=term.replace(f'@{j}',kn[co[j][0],co[j][1]])
        out.append(P+f'have {h} := {term}')
        t=s.rec(ex+pre+[(vec,r,h)],us,ind)
        if t is None:return None
        return out+t
def job(a):
    X,Y,I,mx=a;g=G(X,Y,I);t=g.run(mx);return t,g.lv
if __name__=='__main__':
    OUT=sys.argv[1]; os.makedirs(OUT,exist_ok=True)
    J=[(X,Y,I,1500) for X,Y in PATS for I in range(3)]
    with Pool() as p:R=p.map(job,J,chunksize=1)
    s5='(S 0).s + (S 1).s + (S 2).s + (S 3).s + (S 4).s'
    TXT=[('3 / 2','5 / 3','L + 2 / 3','2','L + 1'),('4 / 3','3 / 2','L + 2 / 3','L + 1 / 2','2 + L / 3'),('6 / 5','4 / 3','2','L + 1 / 2','2 + L / 3')]
    files={'Pat5a':[],'Pat5b':[],'Pat5c':[],'Pat5d':[]}
    for n,((X,Y,I,_),(t,_)) in enumerate(zip(J,R)):
        k=n//3;lo,hi,c4,c3,tg=TXT[I]
        ed=' '.join(f'(x{a}{b} : XE (S {a}) (S {b}))' for a,b in X)+' '+' '.join(f'(y{a}{b} : YE (S {a}) (S {b}))' for a,b in Y)
        th=f"set_option maxHeartbeats 4000000 in\ntheorem pat{k}_{I} {{S : Fin 5 → Sq}} {{L : ℝ}} (iS : ∀ i, (S i).In L) (h1 : {lo} ≤ L) (h2 : L ≤ {hi}) (hz : Sz S L ({c4}) ({c3}))\n    (hT : {tg} < {s5}) {ed} : False := by\n"+'\n'.join('  '+l for l in t)+'\n'
        files['Pat5a' if k<8 or k in(10,11,13) else {8:'Pat5b',9:'Pat5c',12:'Pat5d'}[k]].append(th)
    for f,l in files.items():
        open(f'{OUT}/{f}.lean','w').write('/- Generated: the graphs for five squares, one case per range of `X`. The case trees come from a linear program; Lean checks every step. -/\nimport Stanley.Dir5\nset_option linter.unusedVariables false\nnamespace Stanley\n\n'+'\n'.join(l)+'end Stanley\n')
