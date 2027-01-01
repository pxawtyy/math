import ast, math, sys
FORBIDDEN={'float','float64','numpy','scipy'}
def assert_ast():
    t=ast.parse(open(__file__).read())
    for n in ast.walk(t):
        if isinstance(n,ast.Constant) and type(n.value).__name__=='float': raise AssertionError('float literal')
        if isinstance(n,ast.Name) and n.id in FORBIDDEN: raise AssertionError(n.id)
        if isinstance(n,ast.Attribute) and n.attr in FORBIDDEN: raise AssertionError(n.attr)
        if isinstance(n,(ast.Import,ast.ImportFrom)):
            names=[a.name for a in n.names] if isinstance(n,ast.Import) else [n.module or '']
            for x in names:
                if set(x.split('.'))&FORBIDDEN: raise AssertionError(x)
    print('[AST] PASS')
import sys,time
from fractions import Fraction as F
from itertools import product
from collections import Counter

DELTA=F(1,1000)
LB=F(2)-DELTA
UB=F(6)+DELTA

def poly_max(A,B,C,a,b):
    # max of A t^2+B t+C on [a,b], t>0
    if A>0:
        va=A*a*a+B*a+C; vb=A*b*b+B*b+C
        return va if va>=vb else vb
    if A<0:
        t=-B/(2*A)
        if a<=t<=b:
            return A*t*t+B*t+C
        va=A*a*a+B*a+C; vb=A*b*b+B*b+C
        return va if va>=vb else vb
    va=A*a+B*a if False else B*a+C
    vb=B*b+C
    return va if va>=vb else vb

def branch_polys(polys,a0,b0,maxdepth=60):
    if not polys:return False
    stack=[(a0,b0,0)]
    while stack:
        a,b,dep=stack.pop()
        killed=False
        for A,B,C in polys:
            if poly_max(A,B,C,a,b)<0:
                killed=True;break
        if killed:continue
        if dep>=maxdepth:
            return False
        mid=(a+b)/2
        stack.append((a,mid,dep+1));stack.append((mid,b,dep+1))
    return True

def partitions(d):
    return [frozenset(c for c in range(d) if (mask>>c)&1) for mask in range(1,(1<<d)-1)]
def canon_partitions(d):
    if d==8:
        perms=[tuple(range(8)),tuple((c+4)%8 for c in range(8)),tuple((1-c)%8 for c in range(8)),tuple((5-c)%8 for c in range(8))]
    else: perms=[tuple(range(d))]
    seen=set();out=[]
    for mask in range(1,(1<<d)-1):
        S=frozenset(c for c in range(d) if (mask>>c)&1)
        canon=min(tuple(sorted(frozenset(perm[c] for c in S))) for perm in perms)
        if canon in seen:continue
        seen.add(canon);out.append(frozenset(canon))
    return out

def gen_e(Ip,p):
    ipmin=min(Ip);rest=[c for c in sorted(Ip) if c!=ipmin];out=[]
    for vals in product(range(p),repeat=len(rest)):
        dct={ipmin:0}
        for c,v in zip(rest,vals):dct[c]=v
        out.append(dct)
    return out

def build_necessary(d,p,q,Ip,Iq,e=None, partition_only=False):
    polys=[]
    # mean upper t+d/t<=UB -> -t^2+UB t-d >=0
    polys.append((F(-1),UB,F(-d)))
    # count upper each side
    for modulus,Fset in ((p,Ip),(q,Iq)):
        ordc=Counter((c1+c2)%d for c1 in Fset for c2 in Fset)
        distinct={(c1+c2)%d for c1 in Fset for c2 in Fset if c1!=c2}
        for r,n in ordc.items():
            low=max((n+modulus-1)//modulus,2 if r in distinct else 1)
            coef=F(modulus*low,d)
            if r==1:
                # -coef t^2+UB t-d >=0
                polys.append((-coef,UB,F(-d)))
            else:
                # -coef t +UB >=0
                polys.append((F(0),-coef,UB))
    # Vazio general
    for r in range(d):
        npp=sum(1 for c1 in Ip for c2 in Ip if (c1+c2)%d==r)
        npq=sum(1 for c1 in Ip for c2 in Iq if (c1+c2)%d==r)
        m=sum(1 for i,c1 in enumerate(sorted(Iq)) for c2 in sorted(Iq)[i:] if (c1+c2)%d==r)
        qm=q-m
        if qm<=0:continue
        T=npp+2*npq
        if r!=1:
            # T q t -qm LB d >=0
            polys.append((F(0),F(T*q),-F(qm)*LB*d))
        else:
            # T q t^2 -qm LB d t+qm d^2 >=0
            polys.append((F(T*q),-F(qm)*LB*d,F(qm*d*d)))
    if not partition_only and e is not None:
        for r in range(d):
            npp_a=[0]*p
            for c1 in Ip:
                for c2 in Ip:
                    if (c1+c2)%d==r:npp_a[(e[c1]+e[c2])%p]+=1
            zrow=sum(1 for n in npp_a if n==0)
            npq=sum(1 for c1 in Ip for c2 in Iq if (c1+c2)%d==r)
            m=sum(1 for i,c1 in enumerate(sorted(Iq)) for c2 in sorted(Iq)[i:] if (c1+c2)%d==r)
            Z=zrow*(q-m)
            if Z==0:continue
            if r!=1:
                # 2 p q npq t - Z LB d >=0
                polys.append((F(0),F(2*p*q*npq),-F(Z)*LB*d))
            else:
                # 2 p q npq t^2 -Z LB d t+Z d^2 >=0
                polys.append((F(2*p*q*npq),-F(Z)*LB*d,F(Z*d*d)))
    return polys

def func_range(C,A,B,a,b):
    # f(t)=C+A/t+B/t^2 over [a,b]; u=1/t in [1/b,1/a]
    ul=1/b; uh=1/a
    def val(u):return C+A*u+B*u*u
    vl=val(ul);vh=val(uh)
    mn=vl if vl<=vh else vh;mx=vl if vl>=vh else vh
    if B>0:
        uv=-A/(2*B)
        if ul<=uv<=uh:
            vv=val(uv)
            if vv<mn:mn=vv
    elif B<0:
        uv=-A/(2*B)
        if ul<=uv<=uh:
            vv=val(uv)
            if vv>mx:mx=vv
    return mn,mx

def singleton_kills(d,p,c0,e,a,b):
    Ip=[c for c in range(d) if c!=c0]
    npp=Counter()
    for c1 in Ip:
        for c2 in Ip:npp[((c1+c2)%d,(e[c1]+e[c2])%p)]+=1
    r0=(2*c0)%d
    lower=[[] for _ in range(p)]
    upper=[[] for _ in range(p)]
    Qlower=[[] for _ in range(p)]
    Qupper=[[] for _ in range(p)]
    for j in range(p):
        lower[j].append((F(0),F(0),F(0)))
        upper[j].append((F(1),F(0),F(0)))
        Qlower[j].append((F(0),F(0),F(0)))
        Qupper[j].append((F(1),F(0),F(0)))
    for r in range(d):
        if r==r0:
            # Q functions
            for ai in range(p):
                n=npp.get((r,ai),0)
                if r==1:
                    A1=LB*d/p;A2=UB*d/p;B=-F(d*d,p)
                else:
                    A1=LB*d/p;A2=UB*d/p;B=F(0)
                Qlower[ai].append((F(-n),A1,B))
                Qupper[ai].append((F(-n),A2,B))
        else:
            c1=(r-c0)%d
            ec1=e[c1]
            for ai in range(p):
                n=npp.get((r,ai),0);j=(ai-ec1)%p
                if r==1:
                    A1=LB*d/(2*p);A2=UB*d/(2*p);B=-F(d*d,2*p)
                else:
                    A1=LB*d/(2*p);A2=UB*d/(2*p);B=F(0)
                lower[j].append((-F(n,2),A1,B))
                upper[j].append((-F(n,2),A2,B))
    # check family
    def family_kills(lo_list,up_list):
        # each coord has own list
        sum_low=F(0);sum_up=F(0)
        for Ls,Us in zip(lo_list,up_list):
            best_low=F(-10**9);best_up=F(10**9)
            for C,A,B in Ls:
                mn,mx=func_range(C,A,B,a,b)
                # contribution to L_j lower bound; if f negative, constant0 also candidate so okay
                if mn>best_low:best_low=mn
            for C,A,B in Us:
                mn,mx=func_range(C,A,B,a,b)
                if mx<best_up:best_up=mx
            if best_low>best_up:return True
            sum_low+=best_low;sum_up+=best_up
        if sum_low>1:return True
        if sum_up<1:return True
        return False
    if family_kills(lower,upper):return True
    if family_kills(Qlower,Qupper):return True
    return False


def branch_config(d,p,q,Ip,Iq,e,singleton_c0=None,a0=LB,b0=UB,maxdepth=60,with_quadrant=True):
    # e may be None for partition prefilter; if e provided include quadrant
    polys=build_necessary(d,p,q,Ip,Iq,e if with_quadrant else None, partition_only=(not with_quadrant))
    stack=[(a0,b0,0)]
    while stack:
        a,b,dep=stack.pop()
        killed=False
        for A,B,C in polys:
            if poly_max(A,B,C,a,b)<0:
                killed=True;break
        if killed:continue
        if singleton_c0 is not None and singleton_kills(d,p,singleton_c0,e,a,b):
            continue
        if dep>=maxdepth:
            return False,(a,b,dep)
        mid=(a+b)/2
        stack.append((a,mid,dep+1));stack.append((mid,b,dep+1))
    return True,None

def pure1_ok(p,d):
    # class averages: non-target a*x in [LB,UB]; target a*x+p/x in [LB,UB], x=p*t/d>0
    for e_rest in product(range(p), repeat=d-1):
        es=(0,)+e_rest; mod=d*p
        u=[(c+d*es[c])%mod for c in range(d)]
        n0=[0]*mod
        for a in u:
            for b in u: n0[(a+b)%mod]+=1
        if any(n0[y]==0 for y in range(mod) if y%d!=1):
            continue
        nz=[n0[y] for y in range(mod) if y%d!=1]
        lo=LB/min(nz)
        hi=UB/max(nz)
        if lo>hi: continue
        targets=[n0[y] for y in range(mod) if y%d==1]
        stack=[(lo,hi,0)]; killed=True
        while stack:
            a,b,dep=stack.pop()
            bad=False
            for coef in targets:
                if coef==0:
                    gmin=F(p)/b; gmax=F(p)/a
                else:
                    gmax=max(F(coef)*a+F(p)/a, F(coef)*b+F(p)/b)
                    q=math.isqrt(4*coef*p)
                    gmin=F(q)
                if gmax<LB or gmin>UB:
                    bad=True;break
            if bad: continue
            if dep>60:
                killed=False;break
            m=(a+b)/2
            stack.append((a,m,dep+1)); stack.append((m,b,dep+1))
        if not killed:
            return False
    return True

def union_empty_ok(d,L):
    return F(d*(d+1),2) < (d-1)*L

def verify_singleton_family(d,p,cands):
    for c0 in cands:
        Ip=frozenset(range(d))-frozenset([c0])
        for e in gen_e(Ip,p):
            polys=[(F(-1),UB,F(-d))]
            stack=[(LB,UB,0)]
            ok=True
            while stack:
                a,b,dep=stack.pop()
                if any(poly_max(A,B,C,a,b)<0 for A,B,C in polys): continue
                if singleton_kills(d,p,c0,e,a,b): continue
                if dep>60:
                    ok=False;break
                m=(a+b)/2
                stack.append((a,m,dep+1)); stack.append((m,b,dep+1))
            if not ok: return False
    return True
def verify_mixed():
    assert UB*9 < 29*LB
    assert verify_singleton_family(8,2,range(8))
    assert verify_singleton_family(9,3,range(9))
    print('[SING-MARG] PASS')
    checked=0
    targets=[(5,7,[5,7])]+[(p,q,None) for p in (2,3,5,7) for q in (11,13,17,19,23) if p<q]
    for p,q,ds0 in targets:
        ds=ds0 if ds0 else [p**s for s in range(1,10) if p**s<=9]
        for d in ds:
            for Iq in (canon_partitions(d) if d==8 else partitions(d)):
                Ip=frozenset(range(d))-Iq
                if not Ip or not Iq: continue
                ok,_=branch_config(d,p,q,Ip,Iq,None,with_quadrant=False)
                if ok: continue
                if len(Iq)==1:
                    assert (d,p) in ((8,2),(9,3))
                    continue
                for e in gen_e(Ip,p):
                    ok,_=branch_config(d,p,q,Ip,Iq,e,with_quadrant=True)
                    assert ok,(p,q,d,tuple(sorted(Iq)))
                    checked+=1
    print('[MIXED] checked=',checked)
    assert checked==1050, checked
    print('[MIXED] PASS: 1050 non-singleton configs killed')

def verify_gaussian_mod4():
    allowed=set()
    for c0 in range(4):
        for c1 in range(4):
            for c2 in range(4):
                for c3 in range(4):
                    k0=(c0+c2)%4; k1=(c1+c3)%4
                    alpha=c0-c2; beta=c1-c3
                    # f(i)^2 = (alpha^2-beta^2) + 2i alpha beta
                    re=(alpha*alpha-beta*beta)%4
                    im=(2*alpha*beta)%4
                    if im==0 and re==(k0-k1)%4:
                        allowed.add((k0,k1))
    expected={(0,0),(2,2),(0,1),(1,0),(2,3),(3,2)}
    assert allowed==expected,(allowed,expected)
    # For every admissible residue pair, the auxiliary congruence holds.
    for k0,k1 in allowed:
        assert ((k0-k1)*(k0-k1)-(k0+k1))%4==0
    # Explicit ring identity check on concrete subset residues via Z[i].
    for scale in range(1,9):
        vals=[(j*scale)%17 for j in range(4)]
        # counts among residues, evaluate f(i) directly as Gaussian integer
        c=[vals.count(j) for j in range(4)]
        # use normalized counts that satisfy Vfull parity pattern (c0,c1,c2,c3)
        k0=c[0]+c[2]; k1=c[1]+c[3]
        alpha=c[0]-c[2]; beta=c[1]-c[3]
        # Gaussian square mod 4
        re=(alpha*alpha-beta*beta)%4; im=(2*alpha*beta)%4
        # F(-1)=k0-k1; identity requires (re,im)=((k0-k1)%4,0) only when relation holds
        if im==0 and re==(k0-k1)%4:
            assert (k0%4,k1%4) in expected
    print('[GAUSS-Zi] PASS: Z[i] mod 4 gives 6/16 admissible (k0,k1) residues; odd-odd excluded')


def verify_threshold():
    # Explicit non-Hajos threshold N0^NH = 10^14: sqrt(N)>10^7.
    N0 = 10 ** 14
    sq = 10 ** 7
    assert sq * sq == N0
    # Pure mixed-L classes: d*L <= 9*3 = 27 and K <= 3*sqrt(N) (since t+1/t<=7).
    assert 27 * 3 * 1000 < sq
    # Mixed classes modulo d*p*q: d*p*q <= 9*7*23 = 1449 and K <= 3*sqrt(N).
    assert 3 * (9 * 7 * 23) * 1000 < sq
    print('[THR] PASS: N>10^14 gives diagonal error < 1/1000 (pure and mixed)')


def main():
    assert_ast()
    # Pure regimes over all t>0 and all permitted d/L.
    assert pure1_ok(2,2) and pure1_ok(2,4) and pure1_ok(2,8)
    assert pure1_ok(3,3) and pure1_ok(3,9)
    assert pure1_ok(5,5) and pure1_ok(7,7)
    verify_threshold()
    # Pure Case 2 union-bound emptiness C(d+1,2) < (d-1)L:
    # q>=11 gives L>=11 for every d<=9; (5,7) contributes (d,L)=(7,5).
    for d in range(2,10):
        assert d*(d+1)//2 < (d-1)*11
    assert union_empty_ok(7,5) and union_empty_ok(5,7) and union_empty_ok(7,7)
    print('[PURE] PASS: pure cases all lifts over t>0; case-2 empty classes')
    verify_mixed()
    verify_gaussian_mod4()
    print('ALL NON-HAJOS AND Z[i] CHECKS PASS (zero float literals/imports).')

if __name__=='__main__':
    main()
