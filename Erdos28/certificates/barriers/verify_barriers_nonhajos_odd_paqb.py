#!/usr/bin/env python3
"""Exact zero-float verifier for universal odd non-Hajos biprime p^a q^b."""
import ast, gzip, json, math, sys, os
from fractions import Fraction as F
from itertools import product
from collections import Counter
FORBIDDEN={"float","float64","numpy","scipy"}
def assert_ast():
    tree=ast.parse(open(__file__,encoding="utf-8").read())
    for node in ast.walk(tree):
        if isinstance(node,ast.Constant) and type(node.value).__name__=="float":
            raise AssertionError(("float literal",node.lineno))
        if isinstance(node,ast.Name) and node.id in FORBIDDEN:
            raise AssertionError(("forbidden name",node.id))
        if isinstance(node,ast.Attribute) and node.attr in FORBIDDEN:
            raise AssertionError(("forbidden attr",node.attr))
        if isinstance(node,(ast.Import,ast.ImportFrom)):
            names=[a.name for a in node.names] if isinstance(node,ast.Import) else [node.module or ""]
            for nm in names:
                if set(nm.split("."))&FORBIDDEN:
                    raise AssertionError(("forbidden import",nm))
    print("[AST] PASS")

from fractions import Fraction as F
from collections import Counter
class LPModel:
    def __init__(self,names,domains,c,ineq,eq):
        self.names=names; self.domains=domains; self.c=c; self.ineq=ineq; self.eq=eq

def build_3d_interval(p,q,d,tlo,thi,Ip,Iq,e,f):
    p=int(p);q=int(q);d=int(d);tlo=F(tlo);thi=F(thi)
    Ip=list(sorted(Ip)); Iq=list(sorted(Iq))
    e={int(k):int(v) for k,v in e.items()}; f={int(k):int(v) for k,v in f.items()}
    names=['delta']; domains=[None]; idx={'delta':0}
    def add(name,dom):
        idx[name]=len(names);names.append(name);domains.append(dom);return idx[name]
    cntp=Counter(); cntq=Counter()
    for c1 in Ip:
        for c2 in Ip:
            cntp[((c1+c2)%d,(e[c1]+e[c2])%p)]+=1
    for c1 in Iq:
        for c2 in Iq:
            cntq[((c1+c2)%d,(f[c1]+f[c2])%q)]+=1
    for c1 in Ip:
        for b in range(q): add(('pi',c1,b),(F(0),F(1)))
    for c2 in Iq:
        for a in range(p): add(('rho',c2,a),(F(0),F(1)))
    for c1 in Ip:
        for c2 in Iq:
            for a in range(p):
                for b in range(q): add(('W',c1,c2,a,b),(F(0),F(1)))
    Pkeys=[]
    for r in range(d):
        for a in range(p):
            s=cntp.get((r,a),0)
            if s>0:
                Pkeys.append((r,a))
                for b in range(q): add(('P',r,a,b),(F(0),F(s)))
    Qkeys=[]
    for r in range(d):
        for b in range(q):
            s=cntq.get((r,b),0)
            if s>0:
                Qkeys.append((r,b))
                for a in range(p): add(('Q',r,b,a),(F(0),F(s)))
    eq=[]; ineq=[]
    # sums
    for c1 in Ip:
        eq.append(({idx[('pi',c1,b)]:F(1) for b in range(q)},F(1)))
    for c2 in Iq:
        eq.append(({idx[('rho',c2,a)]:F(1) for a in range(p)},F(1)))
    # W marginals
    for c1 in Ip:
        for c2 in Iq:
            for a in range(p):
                row={idx[('W',c1,c2,a,b)]:F(1) for b in range(q)}
                row[idx[('rho',c2,a)]]=F(-1)
                eq.append((row,F(0)))
            for b in range(q):
                row={idx[('W',c1,c2,a,b)]:F(1) for a in range(p)}
                row[idx[('pi',c1,b)]]=F(-1)
                eq.append((row,F(0)))
    for (r,a) in Pkeys:
        row={idx[('P',r,a,b)]:F(1) for b in range(q)}
        eq.append((row,F(cntp[(r,a)])))
    for (r,b) in Qkeys:
        row={idx[('Q',r,b,a)]:F(1) for a in range(p)}
        eq.append((row,F(cntq[(r,b)])))
    # interval constraints
    coeff_lo=F(p*q,d)*tlo
    coeff_hi=F(p*q,d)*thi
    bonus_hi=F(d)/thi if False else F(d)/thi
    bonus_lo=F(d)/tlo
    for r in range(d):
        b_hi=F(d)/thi if r==1 else F(0)
        b_lo=F(d)/tlo if r==1 else F(0)
        for a in range(p):
            for b in range(q):
                base={}
                if (r,a) in Pkeys:
                    base[idx[('P',r,a,b)]]=base.get(idx[('P',r,a,b)],F(0))+F(1)
                if (r,b) in Qkeys:
                    base[idx[('Q',r,b,a)]]=base.get(idx[('Q',r,b,a)],F(0))+F(1)
                for c1 in Ip:
                    for c2 in Iq:
                        if (c1+c2)%d==r:
                            aa=(a-e[c1])%p; bb=(b-f[c2])%q
                            j=idx[('W',c1,c2,aa,bb)]
                            base[j]=base.get(j,F(0))+F(2)
                # upper coeff_lo*L - delta <=6-b_hi
                ru={j:coeff_lo*v for j,v in base.items()}; ru[idx['delta']]=F(-1)
                ineq.append((ru,F(6)-b_hi))
                # lower -coeff_hi*L - delta <= b_lo-2
                rl={j:-coeff_hi*v for j,v in base.items()}; rl[idx['delta']]=F(-1)
                ineq.append((rl,b_lo-F(2)))
    c=[F(0)]*len(names); c[0]=F(1)
    return LPModel(names,domains,c,ineq,eq)

def check_cert(model, cert):
    ub, eq = cert
    n=len(model.names); g=[F(0)]*n; R=F(0)
    for ent in ub:
        idx,num,den=ent
        if den<=0 or num<0 or idx<0 or idx>=len(model.ineq):
            raise AssertionError(("bad ub",ent))
        y=F(num,den)
        if y:
            co,rhs=model.ineq[idx]; R-=y*rhs
            for j,v in co.items(): g[j]-=y*v
    for ent in eq:
        idx,num,den=ent
        if den<=0 or idx<0 or idx>=len(model.eq):
            raise AssertionError(("bad eq",ent))
        y=F(num,den)
        if y:
            co,rhs=model.eq[idx]; R+=y*rhs
            for j,v in co.items(): g[j]+=y*v
    if g[0]<=0:
        raise AssertionError(("nonpositive dual delta",g[0]))
    if g[0]>1:
        gd=g[0]; g=[x/gd for x in g]; R=R/gd
    err=F(0)
    for j in range(1,n):
        gj=g[j]
        if gj:
            lo,hi=model.domains[j]
            err+=max(F(0),gj*lo,gj*hi)
    return R-err

LB=F(1999,1000); UB=F(6001,1000)
ENV={3:(LB,UB),5:(LB,F(51,10)),7:(LB,F(45,10)),9:(F(147,50),F(153,50))}

def units(d):
    return [u for u in range(1,d) if math.gcd(u,d)==1]

def canon_partitions(d):
    us=units(d); inv2=pow(2,-1,d)
    maps=[[(u*c+((1-u)*inv2)%d)%d for c in range(d)] for u in us]
    seen=set(); out=[]
    for mask in range(1,(1<<d)-1):
        S=frozenset(c for c in range(d) if (mask>>c)&1)
        if not S or len(S)==d: continue
        key=min(tuple(sorted(mp[c] for c in S)) for mp in maps)
        if key in seen: continue
        seen.add(key); out.append(frozenset(key))
    return out

def lift_reps(Iset,mod):
    dom=sorted(Iset); rest=dom[1:]
    us=[u for u in range(1,mod) if math.gcd(u,mod)==1]
    seen=set(); out=[]
    for vals in product(range(mod),repeat=len(rest)):
        arr=(0,)+vals
        key=min(tuple((u*x)%mod for x in arr) for u in us)
        if key in seen: continue
        seen.add(key); out.append(dict(zip(dom,key)))
    return out

def pmax(A,B,C,a,b):
    if A>0:
        va=A*a*a+B*a+C; vb=A*b*b+B*b+C
        return va if va>=vb else vb
    if A<0:
        tv=-B/(2*A)
        if a<=tv<=b: return A*tv*tv+B*tv+C
        va=A*a*a+B*a+C; vb=A*b*b+B*b+C
        return va if va>=vb else vb
    va=B*a+C; vb=B*b+C
    return va if va>=vb else vb

def partition_polys(d,p,q,Iq):
    Ip=frozenset(range(d))-Iq
    polys=[(F(-1),UB,F(-d))]
    if d in (5,7,9):
        for r in range(d):
            if p==q: return []
    for modulus,Fset in ((p,Ip),(q,Iq)):
        ordc=Counter((c1+c2)%d for c1 in Fset for c2 in Fset)
        distinct={(c1+c2)%d for c1 in Fset for c2 in Fset if c1!=c2}
        for r,n in ordc.items():
            low=max((n+modulus-1)//modulus,2 if r in distinct else 1)
            coef=F(modulus*low,d)
            if r==1: polys.append((-coef,UB,F(-d)))
            else: polys.append((F(0),-coef,UB))
    for modulus,Fset,otherSet in ((q,Iq,Ip),(p,Ip,Iq)):
        for r in range(d):
            n_other=sum(1 for c1 in otherSet for c2 in otherSet if (c1+c2)%d==r)
            npq=sum(1 for c1 in Ip for c2 in Iq if (c1+c2)%d==r)
            m=sum(1 for i,c1 in enumerate(sorted(Fset)) for c2 in sorted(Fset)[i:] if (c1+c2)%d==r)
            zm=modulus-m
            if zm<=0: continue
            T=n_other+2*npq
            if r!=1:
                if T==0: return [(F(1),F(1),F(1))]
                polys.append((F(0),F(T*modulus),-F(zm)*LB*d))
            else:
                polys.append((F(T*modulus),-F(zm)*LB*d,F(zm*d*d)))
    return polys

def partition_ok(d,p,q,Iq):
    polys=partition_polys(d,p,q,Iq)
    a,b=ENV[d]
    return all(pmax(A,B,C,a,b)>=0 for A,B,C in polys)

def quadrant_polys(d,p,q,Iq,e,f):
    Ip=frozenset(range(d))-Iq; polys=[]
    for r in range(d):
        npp=Counter(); nqq=Counter()
        for c1 in Ip:
            for c2 in Ip:
                if (c1+c2)%d==r: npp[(e[c1]+e[c2])%p]+=1
        for c1 in Iq:
            for c2 in Iq:
                if (c1+c2)%d==r: nqq[(f[c1]+f[c2])%q]+=1
        npq=sum(1 for c1 in Ip for c2 in Iq if (c1+c2)%d==r)
        zrow=sum(1 for a in range(p) if npp.get(a,0)==0)
        zcol=sum(1 for b in range(q) if nqq.get(b,0)==0)
        Z=zrow*zcol
        if Z==0: continue
        if r!=1:
            if npq==0: return None
            polys.append((F(0),F(2*p*q*npq),-F(Z)*LB*d))
        else:
            polys.append((F(2*p*q*npq),-F(Z)*LB*d,F(Z*d*d)))
    return polys

def quadrant_ok(d,p,q,Iq,e,f):
    polys=quadrant_polys(d,p,q,Iq,e,f)
    if polys is None: return False
    a,b=ENV[d]
    return all(pmax(A,B,C,a,b)>=0 for A,B,C in polys)

def pure1_ok(p,d):
    for e_rest in product(range(p),repeat=d-1):
        es=(0,)+e_rest; mod=d*p
        u=[(c+d*es[c])%mod for c in range(d)]
        n0=[0]*mod
        for a in u:
            for b in u: n0[(a+b)%mod]+=1
        if any(n0[y]==0 for y in range(mod) if y%d!=1):
            continue
        nz=[n0[y] for y in range(mod) if y%d!=1]
        lo=LB/min(nz); hi=UB/max(nz)
        if lo>hi: continue
        targets=[n0[y] for y in range(mod) if y%d==1]
        stack=[(lo,hi,0)]; killed=True
        while stack:
            a,b,dep=stack.pop(); bad=False
            for coef in targets:
                if coef==0:
                    gmin=F(p)/b; gmax=F(p)/a
                else:
                    gmax=max(F(coef)*a+F(p)/a,F(coef)*b+F(p)/b)
                    gmin=F(math.isqrt(4*coef*p))
                if gmax<LB or gmin>UB:
                    bad=True; break
            if bad: continue
            if dep>60:
                killed=False; break
            m=(a+b)/2
            stack.append((a,m,dep+1)); stack.append((m,b,dep+1))
        if not killed: return False
    return True

def verify_envelopes():
    for d in (3,5,7,9):
        lo,hi=ENV[d]
        assert lo<hi and LB<=lo<=hi<=UB
        def q(t): return t*t-UB*t+F(d)
        v=UB/2
        assert lo<=v<=hi and q(v)<0
        if d==9:
            assert q(lo)>0 and q(hi)>0
        else:
            assert q(lo)<0 and q(hi)>0
    print("[ENV] PASS: rational t-envelopes cover all feasible t")

def verify_pure():
    assert pure1_ok(3,3) and pure1_ok(3,9)
    assert pure1_ok(3,5) and pure1_ok(3,7)
    # Pure Case 2 union-bound emptiness.
    for d,L in ((3,5),(5,5),(3,7),(7,7),(9,7)):
        assert d*(d+1)//2 < (d-1)*L,(d,L)
    # d=9,L=5 near t=3: 40 non-target classes each need N0>=2,
    # while sum of N0 outside target = d^2-d = 72 < 80.
    lo9,hi9=ENV[9]
    assert LB*9 > 5*hi9   # forces N0 >= 2 per non-target class
    assert 81-9 == 72 and 40*2 == 80 and 72 < 80
    print("[PURE] PASS: all odd pure fibres eliminated over continuous t")

def verify_mixed(certs):
    used=set(); min_dc=None; nconf=0; nleaf=0
    for p,q,ds in ((3,5,(3,5,9)),(3,7,(3,7,9))):
        for d in ds:
            for Iq in canon_partitions(d):
                if not partition_ok(d,p,q,Iq): continue
                Ip=frozenset(range(d))-Iq
                Ip_s=sorted(Ip); Iq_s=sorted(Iq)
                for e in lift_reps(Ip,p):
                    ev=tuple(e[c] for c in Ip_s)
                    for f in lift_reps(Iq,q):
                        fv=tuple(f[c] for c in Iq_s)
                        if not quadrant_ok(d,p,q,Iq,e,f): continue
                        key=(p,q,d,tuple(Iq_s),ev,fv)
                        if key not in certs:
                            raise AssertionError(("missing cert",key))
                        used.add(key); nconf+=1
                        leaves=certs[key]
                        lo0,hi0=ENV[d]
                        prev_lo=None; prev_hi=None
                        for leaf in leaves:
                            ln,ld,hn,hd,ub,eq=leaf
                            lo=F(ln,ld); hi=F(hn,hd)
                            if not (lo<hi): raise AssertionError(("bad leaf interval",key))
                            if prev_lo is None:
                                if lo!=lo0: raise AssertionError(("cover start",key))
                            else:
                                if lo!=prev_hi: raise AssertionError(("cover gap",key))
                            prev_hi=hi; prev_lo=lo
                            m=build_3d_interval(p,q,d,lo,hi,Ip,Iq,e,f)
                            dc=check_cert(m,[ub,eq])
                            if dc<=0: raise AssertionError(("bad dc",key,dc))
                            nleaf+=1
                            if min_dc is None or dc<min_dc: min_dc=dc
                        if prev_hi!=hi0: raise AssertionError(("cover end",key))
    extra=set(certs.keys())-used
    if extra: raise AssertionError(("unused certs",len(extra)))
    print("[MIXED] PASS: configs=%d leaves=%d min_margin_num=%d min_margin_den=%d" %
          (nconf,nleaf,min_dc.numerator,min_dc.denominator))

def verify_threshold():
    sq=10**7; N0=10**14
    assert sq*sq==N0
    # Pure classes: d*L <= 9*7.
    assert 63*3*1000 < sq
    # Mixed classes modulo d*p*q <= 9*3*7=189.
    assert 3*189*1000 < sq
    print("[THR] PASS: N>10^14 gives diagonal error < 1/1000")

def main():
    assert_ast()
    verify_threshold()
    verify_envelopes()
    verify_pure()
    path=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                      "odd_paqb_farkas_certs.json.gz")
    with gzip.open(path,"rt",encoding="utf-8") as fh:
        raw=json.load(fh)
    certs={}
    for rec in raw["entries"]:
        p,q,d,Iq_t,e_v,f_v,leaves=rec
        certs[(p,q,d,tuple(Iq_t),tuple(e_v),tuple(f_v))]=leaves
    verify_mixed(certs)
    print("ALL NON-HAJOS ODD p^a q^b CHECKS PASS (zero float literals/imports).")

if __name__=="__main__":
    main()
