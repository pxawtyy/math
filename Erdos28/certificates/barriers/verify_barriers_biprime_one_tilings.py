#!/usr/bin/env python3
"""
Zero-float64 exact verifier for the universal biprime cyclic 1-tiling
barrier (barriers.tex, thm:bar_cyclic_one_tilings_biprime_universal).

It verifies:
  [AST] zero float literals/imports, zero numpy/scipy;
  [DIRECT] pure non-mixed fibres (lifts/class-emptiness, exact int/Fraction);
  [LP] rational Farkas certificates for the mixed-fibre marginal LPs,
       Kantorovich 3D LPs, and recursive RLT sign-box LPs;
  [N0] explicit threshold from exact absorption of variable-bound errors.
"""

import ast
import gzip
import json
import os
from collections import Counter
from fractions import Fraction as F
from itertools import product

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def assert_ast():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ == "float":
                raise AssertionError(("float literal", node.lineno))
        if isinstance(node, ast.Name):
            if node.id in FORBIDDEN:
                raise AssertionError(("forbidden name", node.id))
        if isinstance(node, ast.Attribute):
            if node.attr in FORBIDDEN:
                raise AssertionError(("forbidden attribute", node.attr))
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.Import):
                names = [a.name for a in node.names]
            else:
                names = [node.module or ""]
            for nm in names:
                if set(nm.split(".")) & FORBIDDEN:
                    raise AssertionError(("forbidden import", nm))
    print("[AST] PASS")


class LPModel:
    def __init__(self, names, domains, c, ineq, eq):
        # names list; domains list length n: (lo,hi) or None for delta (>=0 but handled)
        self.names=names; self.domains=domains; self.c=c; self.ineq=ineq; self.eq=eq

def _finish(names,domains,c,ineq,eq):
    return LPModel(names,domains,c,ineq,eq)

def build_marginal(d,L,t,K_lifts,J_set,use_mccormick=None):
    # K_lifts: dict c->lift in Z/L for c in K
    # J_set: iterable c for distribution variables over Z/L
    # marginal M_L(r,a)= (L t/d)[ cnt_K(r,a)+Q_{r,a}+2 Sum_{c1 in K,c2 in J,c1+c2=r} var_{c2}(a-x_c1)] + 1_{r=1} d/t
    d=int(d); L=int(L); t=F(t)
    K_list=sorted(K_lifts); J_list=sorted(J_set)
    if use_mccormick is None: use_mccormick=(L==2)
    names=['delta']; domains=[None]  # delta >=0 special
    idx={'delta':0}
    def add(name,dom):
        idx[name]=len(names);names.append(name);domains.append(dom);return idx[name]
    # counts
    cntK=Counter()
    for c1 in K_list:
        for c2 in K_list:
            r=(c1+c2)%d; a=(K_lifts[c1]+K_lifts[c2])%L
            cntK[(r,a)]+=1
    nJJ=Counter()
    for c1 in J_list:
        for c2 in J_list:
            nJJ[(c1+c2)%d]+=1
    ineq=[];eq=[]
    coef=F(L)*t/d
    bonus_r1=F(d)/t
    if not use_mccormick:
        # rho vars
        for c in J_list:
            for a in range(L): add(('rho',c,a),(F(0),F(1)))
        for r in range(d):
            for a in range(L):
                U=F(nJJ.get(r,0))
                add(('Q',r,a),(F(0),U))
        # eq sums rho=1
        for c in J_list:
            row={idx[('rho',c,a)]:F(1) for a in range(L)}
            eq.append((row,F(1)))
        # eq sums Q=nJJ(r)
        for r in range(d):
            row={idx[('Q',r,a)]:F(1) for a in range(L)}
            eq.append((row,F(nJJ.get(r,0))))
        # M rows
        for r in range(d):
            for a in range(L):
                row={}
                # coefficient applied to bracket
                row[idx[('Q',r,a)]]=row.get(idx[('Q',r,a)],F(0))+coef
                for c1 in K_list:
                    for c2 in J_list:
                        if (c1+c2)%d==r:
                            aa=(a-K_lifts[c1])%L
                            j=idx[('rho',c2,aa)]
                            row[j]=row.get(j,F(0))+coef*2
                const=coef*F(cntK.get((r,a),0))+(bonus_r1 if r==1 else F(0))
                # upper: row x - delta <= 6-const
                ru=dict(row); ru[idx['delta']]=F(-1)
                ineq.append((ru,F(6)-const))
                # lower: -row x - delta <= -2+const
                rl={j:-v for j,v in row.items()}; rl[idx['delta']]=F(-1)
                ineq.append((rl,F(-2)+const))
    else:
        # L==2 McCormick
        # u free [-1,1], s [0,1], v[i,j] free[-1,1], Q [0,nJJ]
        for c in J_list:
            add(('u',c), (F(-1),F(1)))
            add(('s',c), (F(0),F(1)))
        pairs=[(i,j) for ii,i in enumerate(J_list) for j in J_list[ii+1:]]
        for i,j in pairs: add(('v',i,j),(F(-1),F(1)))
        for r in range(d):
            for a in range(2):
                add(('Q',r,a),(F(0),F(nJJ.get(r,0))))
        # explicit bounds for u,s,v
        for c in J_list:
            ju=idx[('u',c)]; js=idx[('s',c)]
            ineq.append(({ju:F(1)},F(1)))
            ineq.append(({ju:F(-1)},F(1)))
            # s>=0 handled by variable lower bound; but spec says bounds explicit? s lower 0 as var nonneg okay; add s<=1
            ineq.append(({js:F(1)},F(1)))
            # tangents alpha in +/-1/4,+/-1/2,+/-3/4: 2 alpha u - s <= alpha^2
            for alpha in [F(-3,4),F(-1,2),F(-1,4),F(1,4),F(1,2),F(3,4)]:
                ineq.append(({ju:2*alpha, js:F(-1)},alpha*alpha))
        for i,j in pairs:
            ju=idx[('u',i)];jv=idx[('u',j)];jw=idx[('v',i,j)]
            jsi=idx[('s',i)];jsj=idx[('s',j)]
            # McCormick
            # u_i+u_j-v <=1
            ineq.append(({ju:F(1),jv:F(1),jw:F(-1)},F(1)))
            # -u_i-u_j-v <=1
            ineq.append(({ju:F(-1),jv:F(-1),jw:F(-1)},F(1)))
            # v-u_i+u_j <=1
            ineq.append(({jw:F(1),ju:F(-1),jv:F(1)},F(1)))
            # v+u_i-u_j <=1
            ineq.append(({jw:F(1),ju:F(1),jv:F(-1)},F(1)))
            # 2v - s_i - s_j <=0
            ineq.append(({jw:F(2),jsi:F(-1),jsj:F(-1)},F(0)))
            # -2v - s_i - s_j <=0
            ineq.append(({jw:F(-2),jsi:F(-1),jsj:F(-1)},F(0)))
        # v bounds explicit
        for i,j in pairs:
            jw=idx[('v',i,j)]
            ineq.append(({jw:F(1)},F(1)))
            ineq.append(({jw:F(-1)},F(1)))
        # Q equalities
        for r in range(d):
            # Q0 = 1/2 n + 1/2 sum_{2c=r} s_c + sum_{i<j,ci+cj=r} v_ij
            row0={idx[('Q',r,0)]:F(1)}
            # subtract RHS expression -> Q0 - expr = 1/2 n
            for c in J_list:
                if (2*c)%d==r:
                    row0[idx[('s',c)]]=row0.get(idx[('s',c)],F(0))-F(1,2)
            for i,j in pairs:
                if (i+j)%d==r:
                    row0[idx[('v',i,j)]]=row0.get(idx[('v',i,j)],F(0))-F(1)
            eq.append((row0,F(nJJ.get(r,0),2)))
            # Q1 + expr = n? relation Q1=n - (n/2+...)=n/2-... wait Q0 formula has 1/2 n + rest; Q1 = n - Q0 = n/2 - rest. So Q1 + rest = n/2.
            row1={idx[('Q',r,1)]:F(1)}
            for c in J_list:
                if (2*c)%d==r:
                    row1[idx[('s',c)]]=row1.get(idx[('s',c)],F(0))+F(1,2)
            for i,j in pairs:
                if (i+j)%d==r:
                    row1[idx[('v',i,j)]]=row1.get(idx[('v',i,j)],F(0))+F(1)
            eq.append((row1,F(nJJ.get(r,0),2)))
        # M rows substitute rho_{c,a}=(1+sign u_c)/2 for a=0 sign+, a=1 sign-
        for r in range(d):
            for a in range(2):
                row={idx[('Q',r,a)]:coef}
                const=coef*F(cntK.get((r,a),0))+(bonus_r1 if r==1 else F(0))
                # cross term 2*coef* sum_{c1 in K,c2 in J,c1+c2=r} rho_c2(a - x_c1)
                for c1 in K_list:
                    for c2 in J_list:
                        if (c1+c2)%d==r:
                            bit=(a - K_lifts[c1])%2
                            # 2*rho_c2(bit)= 1 + (1 if bit=0 else -1)*u_{c2}
                            const += coef*F(1)
                            sg=F(1) if bit==0 else F(-1)
                            ju=idx[('u',c2)]
                            row[ju]=row.get(ju,F(0))+coef*sg
                ru=dict(row);ru[idx['delta']]=F(-1);ineq.append((ru,F(6)-const))
                rl={j:-v for j,v in row.items()};rl[idx['delta']]=F(-1);ineq.append((rl,F(-2)+const))
    c=[F(0)]*len(names);c[0]=F(1)
    return LPModel(names,domains,c,ineq,eq)

def build_level2(p,d,q,t,Ip,Iq,e,f):
    # p must 2
    assert p==2
    d=int(d);q=int(q);t=F(t)
    names=['delta'];domains=[None];idx={'delta':0}
    def add(name,dom):
        idx[name]=len(names);names.append(name);domains.append(dom);return idx[name]
    Ip=list(sorted(Ip)); Iq=list(sorted(Iq)); e={int(k):int(v) for k,v in e.items()}; f={int(k):int(v) for k,v in f.items()}
    cntp=Counter();cntq=Counter();diagq=Counter()
    for c1 in Ip:
        for c2 in Ip:
            cntp[((c1+c2)%d,(e[c1]+e[c2])%2)]+=1
    for c1 in Iq:
        diagq[((2*c1)%d,(2*f[c1])%q)]+=1
        for c2 in Iq:
            cntq[((c1+c2)%d,(f[c1]+f[c2])%q)]+=1
    # vars
    for c1 in Ip:
        for b in range(q): add(('pi',c1,b),(F(0),F(1)))
    for c2 in Iq:
        for a in range(2): add(('rho',c2,a),(F(0),F(1)))
    for c1 in Ip:
        for c2 in Iq:
            for a in range(2):
                for b in range(q): add(('W',c1,c2,a,b),(F(0),F(1)))
    # P only where cntp>0
    Pkeys=[]
    for r in range(d):
        for a in range(2):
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
                for a in range(2): add(('Q',r,b,a),(F(0),F(s)))
    eq=[];ineq=[]
    # sums pi/rho
    for c1 in Ip:
        eq.append(({idx[('pi',c1,b)]:F(1) for b in range(q)},F(1)))
    for c2 in Iq:
        eq.append(({idx[('rho',c2,a)]:F(1) for a in range(2)},F(1)))
    # Kantorovich marginals
    for c1 in Ip:
        for c2 in Iq:
            for a in range(2):
                row={idx[('W',c1,c2,a,b)]:F(1) for b in range(q)}
                row[idx[('rho',c2,a)]]=F(-1)
                eq.append((row,F(0)))
            for b in range(q):
                row={idx[('W',c1,c2,a,b)]:F(1) for a in range(2)}
                row[idx[('pi',c1,b)]]=F(-1)
                eq.append((row,F(0)))
    # block sums P/Q
    for (r,a) in Pkeys:
        row={idx[('P',r,a,b)]:F(1) for b in range(q)}
        eq.append((row,F(cntp[(r,a)])))
    for (r,b) in Qkeys:
        row={idx[('Q',r,b,a)]:F(1) for a in range(2)}
        eq.append((row,F(cntq[(r,b)])))
    # diagonal inequality Q_{r,b,0} >= 1/2 diagq(r,b): -Q <= -1/2 diag
    for (r,b),cnt in diagq.items():
        if cnt:
            # Qkey must exist? diag contributes to cntq(r,b), yes
            ineq.append(({idx[('Q',r,b,0)]:F(-1)},-F(cnt,2)))
    coef=2*F(q)*t/d;bonus=F(d)/t
    # M rows
    for r in range(d):
        for a in range(2):
            for b in range(q):
                row={}
                const=bonus if r==1 else F(0)
                if (r,a) in Pkeys:
                    row[idx[('P',r,a,b)]]=row.get(idx[('P',r,a,b)],F(0))+coef
                if (r,b) in Qkeys:
                    row[idx[('Q',r,b,a)]]=row.get(idx[('Q',r,b,a)],F(0))+coef
                for c1 in Ip:
                    for c2 in Iq:
                        if (c1+c2)%d==r:
                            aa=(a-e[c1])%2; bb=(b-f[c2])%q
                            j=idx[('W',c1,c2,aa,bb)]
                            row[j]=row.get(j,F(0))+2*coef
                ru=dict(row);ru[idx['delta']]=F(-1);ineq.append((ru,F(6)-const))
                rl={j:-v for j,v in row.items()};rl[idx['delta']]=F(-1);ineq.append((rl,F(-2)+const))
    c=[F(0)]*len(names);c[0]=F(1)
    return LPModel(names,domains,c,ineq,eq)

def build_level3(p,d,q,t,Ip,Iq,e,f,box):
    # p=2; box dict c->(l,h) Fractions for c in Iq
    assert p==2
    d=int(d);q=int(q);t=F(t)
    names=['delta'];domains=[None];idx={'delta':0}
    def add(name,dom):
        idx[name]=len(names);names.append(name);domains.append(dom);return idx[name]
    Ip=list(sorted(Ip));Iq=list(sorted(Iq)); e={int(k):int(v) for k,v in e.items()}; f={int(k):int(v) for k,v in f.items()}
    cntp=Counter();cntq=Counter();diagq=Counter()
    for c1 in Ip:
        for c2 in Ip:
            cntp[((c1+c2)%d,(e[c1]+e[c2])%2)]+=1
    for c1 in Iq:
        for c2 in Iq:
            cntq[((c1+c2)%d,(f[c1]+f[c2])%q)]+=1
    # variables
    for c1 in Ip:
        for b in range(q): add(('pi',c1,b),(F(0),F(1)))
    for c in Iq:
        l,h=box[c]; add(('u',c),(l,h))
        l,h=box[c]
        smin=min(l*l,h*h) if not (l<=0<=h) else F(0)
        smax=max(l*l,h*h)
        add(('s',c),(smin,smax))
    ipairs=[(Iq[ii],Iq[jj]) for ii in range(len(Iq)) for jj in range(ii+1,len(Iq))]
    for i,j in ipairs:
        li,hi=box[i];lj,hj=box[j]
        vals=[li*lj,li*hj,hi*lj,hi*hj]
        add(('v',i,j),(min(vals),max(vals)))
    for c1 in Ip:
        for c2 in Iq:
            for a in range(2):
                for b in range(q): add(('W',c1,c2,a,b),(F(0),F(1)))
    zpairs=[(Ip[ii],Ip[jj]) for ii in range(len(Ip)) for jj in range(ii,len(Ip))]
    for ci,cj in zpairs:
        for b1 in range(q):
            for b2 in range(q):
                add(('Z',ci,cj,b1,b2),(F(0),F(1)))
    eq=[];ineq=[]
    # pi sums
    for c1 in Ip:
        eq.append(({idx[('pi',c1,b)]:F(1) for b in range(q)},F(1)))
    # W sums / box coupling
    for c1 in Ip:
        for c2 in Iq:
            ju=idx[('u',c2)]
            # sum_b W(...,0,b) -1/2 u =1/2
            row={idx[('W',c1,c2,0,b)]:F(1) for b in range(q)}
            row[ju]=-F(1,2)
            eq.append((row,F(1,2)))
            row={idx[('W',c1,c2,1,b)]:F(1) for b in range(q)}
            row[ju]=row.get(ju,F(0))+F(1,2)
            eq.append((row,F(1,2)))
            for b in range(q):
                row={idx[('W',c1,c2,a,b)]:F(1) for a in range(2)}
                row[idx[('pi',c1,b)]]=F(-1)
                eq.append((row,F(0)))
    # Z marginals and symmetry
    for ci,cj in zpairs:
        for b1 in range(q):
            row={idx[('Z',ci,cj,b1,b2)]:F(1) for b2 in range(q)}
            row[idx[('pi',ci,b1)]]=F(-1)
            eq.append((row,F(0)))
        for b2 in range(q):
            row={idx[('Z',ci,cj,b1,b2)]:F(1) for b1 in range(q)}
            row[idx[('pi',cj,b2)]]=F(-1)
            eq.append((row,F(0)))
        if ci==cj:
            for b1 in range(q):
                for b2 in range(b1+1,q):
                    eq.append(({idx[('Z',ci,ci,b1,b2)]:F(1),idx[('Z',ci,ci,b2,b1)]:F(-1)},F(0)))
    # box u bounds explicit
    for c in Iq:
        l,h=box[c]
        ineq.append(({idx[('u',c)]:F(1)},h))
        ineq.append(({idx[('u',c)]:F(-1)},-l))
        # s bounds explicit
        l,h=box[c]; smin=min(l*l,h*h) if not (l<=0<=h) else F(0); smax=max(l*l,h*h)
        ineq.append(({idx[('s',c)]:F(1)},smax))
        ineq.append(({idx[('s',c)]:F(-1)},-smin))
        # secant s-(l+h)u <= -lh
        ineq.append(({idx[('s',c)]:F(1),idx[('u',c)]:-(l+h)},-l*h))
        # lower tangents 2 alpha u - s <= alpha^2
        for frac in [F(1,4),F(1,2),F(3,4)]:
            alpha=l+frac*(h-l)
            ineq.append(({idx[('u',c)]:2*alpha,idx[('s',c)]:F(-1)},alpha*alpha))
    # v McCormick + bounds
    for i,j in ipairs:
        li,hi=box[i];lj,hj=box[j]
        jv=idx[('v',i,j)];ui=idx[('u',i)];uj=idx[('u',j)]
        vals=[li*lj,li*hj,hi*lj,hi*hj];vmin=min(vals);vmax=max(vals)
        ineq.append(({jv:F(1)},vmax));ineq.append(({jv:F(-1)},-vmin))
        # v >= li uj + lj ui - li lj -> -v+li uj+lj ui <= li lj
        ineq.append(({jv:F(-1),uj:li,ui:lj},li*lj))
        ineq.append(({jv:F(-1),uj:hi,ui:hj},hi*hj))
        # v <= hi uj + lj ui - hi lj -> v -hi uj -lj ui <= -hi lj
        ineq.append(({jv:F(1),uj:-hi,ui:-lj},-hi*lj))
        # v <= li uj + hj ui - li hj
        ineq.append(({jv:F(1),uj:-li,ui:-hj},-li*hj))
    # W bounds explicit 0..1 maybe variable nonneg + add <=1
    # and McCormick for W
    for c1 in Ip:
        for c2 in Iq:
            l,h=box[c2]
            for a in range(2):
                if a==0: rlo=(1+l)/2; rhi=(1+h)/2
                else: rlo=(1-h)/2; rhi=(1-l)/2
                # r = (1 + sgn u)/2 where sgn=+1 for a0, -1 for a1
                # use helper coeff: r = const_r + cu*u
                # a0: 1/2 + u/2; a1: 1/2 - u/2
                const_r=F(1,2); cu=F(1,2) if a==0 else F(-1,2)
                for b in range(q):
                    jw=idx[('W',c1,c2,a,b)]; jp=idx[('pi',c1,b)]; ju=idx[('u',c2)]
                    ineq.append(({jw:F(1)},F(1))) # explicit upper; lower var nonneg
                    # w >= rlo*pi -> -w + rlo*pi <=0
                    ineq.append(({jw:F(-1),jp:rlo},F(0)))
                    # w >= rhi*pi + r - rhi => -w + rhi*pi + r <= rhi
                    row={jw:F(-1),jp:rhi,ju:cu};rhs=rhi-const_r
                    ineq.append((row,rhs))
                    # w <= rhi*pi => w - rhi*pi <=0
                    ineq.append(({jw:F(1),jp:-rhi},F(0)))
                    # w <= rlo*pi + r - rlo => w - rlo*pi - r <= -rlo
                    row={jw:F(1),jp:-rlo,ju:-cu};rhs=-rlo+const_r
                    ineq.append((row,rhs))
    # Z constraints
    for c in Ip:
        # Cauchy-Schwarz sum_b Z_ccbb >=1/q => -sum <= -1/q
        row={idx[('Z',c,c,b,b)]:F(-1) for b in range(q)}
        ineq.append((row,-F(1,q)))
        for b in range(q):
            jz=idx[('Z',c,c,b,b)];jp=idx[('pi',c,b)]
            # Z<=pi
            ineq.append(({jz:F(1),jp:F(-1)},F(0)))
            # tangents 2 alpha pi - Z <= alpha^2
            for alpha in [F(1,5),F(1,2),F(4,5)]:
                ineq.append(({jp:2*alpha,jz:F(-1)},alpha*alpha))
    for ci,cj in zpairs:
        for b1 in range(q):
            for b2 in range(q):
                jz=idx[('Z',ci,cj,b1,b2)]
                # McCormick lower: Z >= pi_i+pi_j-1 -> -Z+pi_i+pi_j <=1
                ineq.append(({jz:F(-1),idx[('pi',ci,b1)]:F(1),idx[('pi',cj,b2)]:F(1)},F(1)))
                # AM-GM: Z <= 1/2(Z_ii + Z_jj) -> Z -1/2 Zii -1/2 Zjj <=0
                ineq.append(({jz:F(1),idx[('Z',ci,ci,b1,b1)]:-F(1,2),idx[('Z',cj,cj,b2,b2)]:-F(1,2)},F(0)))
    coef=2*F(q)*t/d;bonus=F(d)/t
    # M rows
    for r in range(d):
        for a in range(2):
            for b in range(q):
                row={};const=bonus if r==1 else F(0)
                # P contribution from Z
                for ii,ci in enumerate(Ip):
                    for cj in Ip[ii:]:
                        if (ci+cj)%d!=r or (e[ci]+e[cj])%2!=a: continue
                        mult=1 if ci==cj else 2
                        for b1 in range(q):
                            b2=(b-b1)%q
                            jz=idx[('Z',ci,cj,b1,b2)]
                            row[jz]=row.get(jz,F(0))+coef*mult
                # Q contribution
                # Q = 1/2 cntq(r,b) + (-1)^a ( 1/2 sum diag s + sum distinct v )
                cnt=cntq.get((r,b),0)
                const += coef*F(cnt,2)
                sign=F(1) if a==0 else F(-1)
                for c in Iq:
                    if (2*c)%d==r and (2*f[c])%q==b:
                        js=idx[('s',c)]
                        const += coef*sign*F(1,2)*F(0) # s variable no const
                        row[js]=row.get(js,F(0))+coef*sign*F(1,2)
                for i,j in ipairs:
                    if (i+j)%d==r and (f[i]+f[j])%q==b:
                        jv=idx[('v',i,j)]
                        row[jv]=row.get(jv,F(0))+coef*sign
                # cross W: 2*coef * sum W(c1,c2,(a-e)mod2, b-f)
                for c1 in Ip:
                    for c2 in Iq:
                        if (c1+c2)%d==r:
                            aa=(a-e[c1])%2; bb=(b-f[c2])%q
                            jw=idx[('W',c1,c2,aa,bb)]
                            row[jw]=row.get(jw,F(0))+2*coef
                ru=dict(row);ru[idx['delta']]=F(-1);ineq.append((ru,F(6)-const))
                rl={j:-v for j,v in row.items()};rl[idx['delta']]=F(-1);ineq.append((rl,F(-2)+const))
    c=[F(0)]*len(names);c[0]=F(1)
    return LPModel(names,domains,c,ineq,eq)


# part3: verifier helpers and main (to concatenate after builders)


def build_level3_rlt(p,d,q,t,Ip,Iq,e,f,box,pibox=None):
    # p=2; box: dict c in Iq -> (l,h) for u_c; pibox: dict (c,b)->(l,h) for pi_{c,b}
    assert p==2
    d=int(d);q=int(q);t=F(t)
    Ip=list(sorted(Ip));Iq=tuple(sorted(Iq)); e={int(k):int(v) for k,v in e.items()}; f={int(k):int(v) for k,v in f.items()}
    if pibox is None:
        pibox={}
        for c in Ip:
            for b in range(q):
                pibox[(c,b)]=(F(0),F(1))
    else:
        pibox={ (int(k[0]),int(k[1])): (F(v[0]),F(v[1])) for k,v in pibox.items() }
    cntp=Counter();cntq=Counter()
    for c1 in Ip:
        for c2 in Ip:
            cntp[((c1+c2)%d,(e[c1]+e[c2])%2)]+=1
    for c1 in Iq:
        for c2 in Iq:
            cntq[((c1+c2)%d,(f[c1]+f[c2])%q)]+=1
    names=['delta'];domains=[None];idx={'delta':0}
    def add(name,dom):
        idx[name]=len(names);names.append(name);domains.append(dom);return idx[name]
    def add_row(dct,key,val):
        if val:
            dct[key]=dct.get(key,F(0))+val
    # variables
    for c1 in Ip:
        for b in range(q):
            lb,hb=pibox[(c1,b)]
            add(('pi',c1,b),(lb,hb))
    for c in Iq:
        l,h=box[c]; add(('u',c),(l,h))
        smin=F(0) if l<=0<=h else min(l*l,h*h)
        smax=max(l*l,h*h)
        add(('s',c),(smin,smax))
    ipairs=[(Iq[ii],Iq[jj]) for ii in range(len(Iq)) for jj in range(ii+1,len(Iq))]
    for i,j in ipairs:
        li,hi=box[i];lj,hj=box[j]
        vals=[li*lj,li*hj,hi*lj,hi*hj]
        add(('v',i,j),(min(vals),max(vals)))
    for c1 in Ip:
        for c2 in Iq:
            for a in range(2):
                l,h=box[c2]
                if a==0: rlo=(1+l)/2; rhi=(1+h)/2
                else: rlo=(1-h)/2; rhi=(1-l)/2
                for b in range(q):
                    lb,hb=pibox[(c1,b)]
                    wlo=rlo*lb; whi=rhi*hb
                    add(('W',c1,c2,a,b),(wlo,whi))
    zpairs=[(Ip[ii],Ip[jj]) for ii in range(len(Ip)) for jj in range(ii,len(Ip))]
    for ci,cj in zpairs:
        for b1 in range(q):
            li,hi=pibox[(ci,b1)]
            for b2 in range(q):
                lj,hj=pibox[(cj,b2)]
                zlo=li*lj; zhi=hi*hj
                add(('Z',ci,cj,b1,b2),(zlo,zhi))
    eq=[];ineq=[]
    def add_lin(dct,terms):
        # terms list (var_idx, coeff)
        for jj,v in terms:
            if v:
                dct[jj]=dct.get(jj,F(0))+v
    # pi sums
    for c1 in Ip:
        eq.append(({idx[('pi',c1,b)]:F(1) for b in range(q)},F(1)))
    # W marginals and box McCormick
    for c1 in Ip:
        for c2 in Iq:
            ju=idx[('u',c2)]
            row={idx[('W',c1,c2,0,b)]:F(1) for b in range(q)}
            row[ju]=row.get(ju,F(0))-F(1,2)
            eq.append((row,F(1,2)))
            row={idx[('W',c1,c2,1,b)]:F(1) for b in range(q)}
            row[ju]=row.get(ju,F(0))+F(1,2)
            eq.append((row,F(1,2)))
            for b in range(q):
                row={idx[('W',c1,c2,a,b)]:F(1) for a in range(2)}
                row[idx[('pi',c1,b)]]=F(-1)
                eq.append((row,F(0)))
            l,h=box[c2]
            for a in range(2):
                if a==0: rlo=(1+l)/2; rhi=(1+h)/2; const_r=F(1,2); cu=F(1,2)
                else: rlo=(1-h)/2; rhi=(1-l)/2; const_r=F(1,2); cu=-F(1,2)
                for b in range(q):
                    lb,hb=pibox[(c1,b)]
                    jw=idx[('W',c1,c2,a,b)]; jp=idx[('pi',c1,b)]
                    # w <= hb? explicit upper maybe tight domain already; keep <=1
                    # 1: -w + rlo*pi + lb*rho <= rlo*lb
                    row={}; add_lin(row,[(jw,F(-1)),(jp,rlo),(ju,lb*cu)]); rhs=rlo*lb-lb*const_r
                    ineq.append((row,rhs))
                    # 2: -w + rhi*pi + hb*rho <= rhi*hb
                    row={}; add_lin(row,[(jw,F(-1)),(jp,rhi),(ju,hb*cu)]); rhs=rhi*hb-hb*const_r
                    ineq.append((row,rhs))
                    # 3: w - rhi*pi - lb*rho <= -rhi*lb
                    row={}; add_lin(row,[(jw,F(1)),(jp,-rhi),(ju,-lb*cu)]); rhs=-rhi*lb+lb*const_r
                    ineq.append((row,rhs))
                    # 4: w - rlo*pi - hb*rho <= -rlo*hb
                    row={}; add_lin(row,[(jw,F(1)),(jp,-rlo),(ju,-hb*cu)]); rhs=-rlo*hb+hb*const_r
                    ineq.append((row,rhs))
    # Z marginals, symmetry
    for ci,cj in zpairs:
        for b1 in range(q):
            row={idx[('Z',ci,cj,b1,b2)]:F(1) for b2 in range(q)}
            row[idx[('pi',ci,b1)]]=F(-1)
            eq.append((row,F(0)))
        for b2 in range(q):
            row={idx[('Z',ci,cj,b1,b2)]:F(1) for b1 in range(q)}
            row[idx[('pi',cj,b2)]]=F(-1)
            eq.append((row,F(0)))
        if ci==cj:
            for b1 in range(q):
                for b2 in range(b1+1,q):
                    eq.append(({idx[('Z',ci,ci,b1,b2)]:F(1),idx[('Z',ci,ci,b2,b1)]:F(-1)},F(0)))
    # u bounds/tangents, s
    for c in Iq:
        l,h=box[c]
        ineq.append(({idx[('u',c)]:F(1)},h))
        ineq.append(({idx[('u',c)]:F(-1)},-l))
        smin=F(0) if l<=0<=h else min(l*l,h*h)
        smax=max(l*l,h*h)
        ineq.append(({idx[('s',c)]:F(1)},smax))
        ineq.append(({idx[('s',c)]:F(-1)},-smin))
        ineq.append(({idx[('s',c)]:F(1),idx[('u',c)]:-(l+h)},-l*h))
        for frac in [F(1,4),F(1,2),F(3,4)]:
            alpha=l+frac*(h-l)
            ineq.append(({idx[('u',c)]:2*alpha,idx[('s',c)]:F(-1)},alpha*alpha))
    # v McCormick
    for i,j in ipairs:
        li,hi=box[i];lj,hj=box[j]
        jv=idx[('v',i,j)];ui=idx[('u',i)];uj=idx[('u',j)]
        vals=[li*lj,li*hj,hi*lj,hi*hj];vmin=min(vals);vmax=max(vals)
        ineq.append(({jv:F(1)},vmax));ineq.append(({jv:F(-1)},-vmin))
        ineq.append(({jv:F(-1),uj:li,ui:lj},li*lj))
        ineq.append(({jv:F(-1),uj:hi,ui:hj},hi*hj))
        ineq.append(({jv:F(1),uj:-hi,ui:-lj},-hi*lj))
        ineq.append(({jv:F(1),uj:-li,ui:-hj},-li*hj))
    # Z constraints
    for c in Ip:
        row={idx[('Z',c,c,b,b)]:F(-1) for b in range(q)}
        ineq.append((row,-F(1,q)))
        for b in range(q):
            jz=idx[('Z',c,c,b,b)];jp=idx[('pi',c,b)]
            lb,hb=pibox[(c,b)]
            # Z<=pi_b (global)
            ineq.append(({jz:F(1),jp:F(-1)},F(0)))
            # global tangents
            for alpha in [F(1,5),F(1,2),F(4,5)]:
                ineq.append(({jp:2*alpha,jz:F(-1)},alpha*alpha))
            # box secant upper: Z - (lb+hb)pi <= -lb*hb
            ineq.append(({jz:F(1),jp:-(lb+hb)},-lb*hb))
            # box tangents lower
            for frac in [F(1,4),F(1,2),F(3,4)]:
                alpha=lb+frac*(hb-lb)
                ineq.append(({jp:2*alpha,jz:F(-1)},alpha*alpha))
    for ci,cj in zpairs:
        for b1 in range(q):
            li,hi=pibox[(ci,b1)]; jpi=idx[('pi',ci,b1)]
            for b2 in range(q):
                lj,hj=pibox[(cj,b2)]; jpj=idx[('pi',cj,b2)]
                jz=idx[('Z',ci,cj,b1,b2)]
                # global McCormick lower
                ineq.append(({jz:F(-1),jpi:F(1),jpj:F(1)},F(1)))
                # four box McCormick
                # z >= li*pj + lj*pi - li*lj
                row={};add_lin(row,[(jz,F(-1)),(jpj,li),(jpi,lj)])
                ineq.append((row,li*lj))
                # z >= hi*pj + hj*pi - hi*hj
                row={};add_lin(row,[(jz,F(-1)),(jpj,hi),(jpi,hj)])
                ineq.append((row,hi*hj))
                # z <= hi*pj + lj*pi - hi*lj
                row={};add_lin(row,[(jz,F(1)),(jpj,-hi),(jpi,-lj)])
                ineq.append((row,-hi*lj))
                # z <= li*pj + hj*pi - li*hj
                row={};add_lin(row,[(jz,F(1)),(jpj,-li),(jpi,-hj)])
                ineq.append((row,-li*hj))
                # AM-GM
                ineq.append(({jz:F(1),idx[('Z',ci,ci,b1,b1)]:-F(1,2),idx[('Z',cj,cj,b2,b2)]:-F(1,2)},F(0)))
    coef=2*F(q)*t/d;bonus=F(d)/t
    # M rows
    for r in range(d):
        for a in range(2):
            for b in range(q):
                row={};const=bonus if r==1 else F(0)
                for ii,ci in enumerate(Ip):
                    for cj in Ip[ii:]:
                        if (ci+cj)%d!=r or (e[ci]+e[cj])%2!=a: continue
                        mult=1 if ci==cj else 2
                        for b1 in range(q):
                            b2=(b-b1)%q
                            jz=idx[('Z',ci,cj,b1,b2)]
                            row[jz]=row.get(jz,F(0))+coef*mult
                cnt=cntq.get((r,b),0)
                const += coef*F(cnt,2)
                sign=F(1) if a==0 else F(-1)
                for c in Iq:
                    if (2*c)%d==r and (2*f[c])%q==b:
                        js=idx[('s',c)]
                        row[js]=row.get(js,F(0))+coef*sign*F(1,2)
                for i,j in ipairs:
                    if (i+j)%d==r and (f[i]+f[j])%q==b:
                        jv=idx[('v',i,j)]
                        row[jv]=row.get(jv,F(0))+coef*sign
                for c1 in Ip:
                    for c2 in Iq:
                        if (c1+c2)%d==r:
                            aa=(a-e[c1])%2; bb=(b-f[c2])%q
                            jw=idx[('W',c1,c2,aa,bb)]
                            row[jw]=row.get(jw,F(0))+2*coef
                ru=dict(row);ru[idx['delta']]=F(-1);ineq.append((ru,F(6)-const))
                rl={j:-v for j,v in row.items()};rl[idx['delta']]=F(-1);ineq.append((rl,F(-2)+const))
    c=[F(0)]*len(names);c[0]=F(1)
    return LPModel(names,domains,c,ineq,eq)


# part3: verifier helpers and main (to concatenate after builders)
PRIMES23 = (2, 3, 5, 7, 11, 13, 17, 19, 23)

def seq(t):
    return ",".join(str(x) for x in t)

def marg_key(side, p, d, q, k, Iq_sorted, vals):
    return side + "|" + str(p) + "|" + str(d) + "|" + str(q) + "|" + str(k) + "|" + seq(Iq_sorted) + "|" + seq(vals)

def config_key(p, d, q, k, Ip_t, Iq_t, e, f):
    return (str(p) + "|" + str(d) + "|" + str(q) + "|" + str(k) + "|" +
            seq(Ip_t) + "|" + seq(Iq_t) + "|" +
            seq([e[c] for c in Ip_t]) + "|" + seq([f[c] for c in Iq_t]))

def box_key(bounds):
    return tuple((c, bounds[c][0].numerator, bounds[c][0].denominator,
                  bounds[c][1].numerator, bounds[c][1].denominator)
                 for c in sorted(bounds))

def factor_small(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac

def canonical_partitions(d):
    if d == 8:
        perms = [tuple(range(8)),
                 tuple((c + 4) % 8 for c in range(8)),
                 tuple((1 - c) % 8 for c in range(8)),
                 tuple((5 - c) % 8 for c in range(8))]
    else:
        perms = [tuple(range(d))]
    seen = set()
    out = []
    for mask in range(1, (1 << d) - 1):
        S = frozenset(c for c in range(d) if (mask >> c) & 1)
        canon = min(tuple(sorted(frozenset(perm[c] for c in S))) for perm in perms)
        if canon in seen:
            continue
        seen.add(canon)
        out.append(frozenset(canon))
    return out

def gen_e(Ip, p):
    ipmin = min(Ip)
    rest = sorted(Ip - {ipmin})
    out = []
    for vals in product(range(p), repeat=len(rest)):
        dct = {ipmin: 0}
        for c, v in zip(rest, vals):
            dct[c] = v
        out.append(dct)
    return out

def normalize_fs(Iq, q):
    iqmin = min(Iq)
    rest = sorted(Iq - {iqmin})
    seen = set()
    out = []
    for vals in product(range(q), repeat=len(rest)):
        arr = (0,) + vals
        first = None
        for v in arr:
            if v % q:
                first = v
                break
        if first is None:
            tup = arr
        else:
            inv = pow(first, -1, q)
            tup = tuple((v * inv) % q for v in arr)
        if tup in seen:
            continue
        seen.add(tup)
        out.append(dict(zip([iqmin] + rest, tup)))
    return out

def partition_kill_margin(d, L, J, t):
    best = F(0)
    coeff = F(L) * t / d
    J = list(J)
    for r in range(d):
        pairs = [(c1, c2) for c1 in J for c2 in J if (c1 + c2) % d == r]
        n = len(pairs)
        if n == 0:
            continue
        low = (n + L - 1) // L
        if any(c1 != c2 for c1, c2 in pairs) and low < 2:
            low = 2
        bonus = F(d) / t if r == 1 else F(0)
        val = coeff * low + bonus
        if val > 6:
            marg = val - 6
            if marg > best:
                best = marg
    return best

def mixed_t_direct_margin(t, d):
    g1 = t + F(d) / t
    vals = [F(0), F(2) - t, t - 6, F(2) - g1, g1 - 6]
    return max(vals)

def lift_convs(d, L):
    N = d * L
    for rest in product(range(L), repeat=d - 1):
        es = (0,) + rest
        u = [c + d * es[c] for c in range(d)]
        n0 = [0] * N
        for a in u:
            for b in u:
                n0[(a + b) % N] += 1
        yield n0

def min_violation_for_lift(n0, d, L, ts, current_min):
    N = d * L
    non = [(y, n0[y]) for y in range(N) if y % d != 1]
    targ = [(y, n0[y]) for y in range(N) if y % d == 1]
    best = current_min
    for t in ts:
        x = F(L) * t / d
        xn = x.numerator
        xd = x.denominator
        bn = F(d) / t
        bnum = bn.numerator
        bden = bn.denominator
        common = xd * bden
        lower = 2 * common
        upper = 6 * common
        broke = False
        for y, val0 in non:
            vn = val0 * xn * bden
            if vn < lower:
                dnum = lower - vn
                if dnum * best.denominator > best.numerator * common:
                    broke = True
                    break
            elif vn > upper:
                dnum = vn - upper
                if dnum * best.denominator > best.numerator * common:
                    broke = True
                    break
        if broke:
            continue
        for y, val0 in targ:
            vn = val0 * xn * bden + bnum * xd
            if vn < lower:
                dnum = lower - vn
                if dnum * best.denominator > best.numerator * common:
                    broke = True
                    break
            elif vn > upper:
                dnum = vn - upper
                if dnum * best.denominator > best.numerator * common:
                    broke = True
                    break
        if broke:
            continue
        # compute exact max violation over all classes
        maxv = F(0)
        for y, val0 in non:
            vn = val0 * xn * bden
            if vn < lower:
                v = lower - vn
            elif vn > upper:
                v = vn - upper
            else:
                v = 0
            if v > 0:
                vv = F(v, common)
                if vv > maxv:
                    maxv = vv
        for y, val0 in targ:
            vn = val0 * xn * bden + bnum * xd
            if vn < lower:
                v = lower - vn
            elif vn > upper:
                v = vn - upper
            else:
                v = 0
            if v > 0:
                vv = F(v, common)
                if vv > maxv:
                    maxv = vv
        if maxv == 0:
            return F(0), False
        if maxv < best:
            best = maxv
    return best, True

def update_state(state, margin, coeff):
    if margin <= 0:
        raise AssertionError("nonpositive margin")
    if margin < state["min_margin"]:
        state["min_margin"] = margin
    bound = coeff / (margin * margin)
    if bound > state["bound"]:
        state["bound"] = bound
        state["witness"] = (margin, coeff)

def direct_pure_checks(state):
    dmin = F(1)

    # Pure Case 1 with concentration prime L in {2,3}
    for L in (2, 3):
        for d in range(2, 10):
            validQs = []
            fac = factor_small(d)
            for Q in PRIMES23:
                if Q == L:
                    continue
                if all(pp in (L, Q) for pp in fac) and fac.get(Q, 0) <= 1:
                    validQs.append(Q)
            if not validQs:
                continue
            ts = set()
            for Q in validQs:
                for k in range(-12, 13):
                    pk = F(L ** k, 1) if k >= 0 else F(1, L ** (-k))
                    for t in (pk * Q, pk / Q):
                        if t > 0 and t + F(1) / t <= 7:
                            ts.add(t)
            ts = sorted(ts)
            for n0 in lift_convs(d, L):
                dmin, ok = min_violation_for_lift(n0, d, L, ts, dmin)
                if not ok:
                    raise AssertionError(("pure1 fail", L, d))

    # Pure Case 1, L >= 5: union-bound class emptiness
    for L in PRIMES23:
        if L < 5:
            continue
        for d in range(2, 10):
            fac = factor_small(d)
            valid = False
            for Q in PRIMES23:
                if Q == L:
                    continue
                if all(pp in (L, Q) for pp in fac) and fac.get(Q, 0) <= 1:
                    valid = True
            if valid:
                if not (F(d * (d + 1), 2) < (d - 1) * L):
                    raise AssertionError(("pure1 union fail", L, d))
    if dmin > 2:
        dmin = F(2)

    # Pure Case 2 for L in {2,3,5}
    for L in (2, 3, 5):
        for P in PRIMES23:
            if P == L:
                continue
            s = 1
            while P ** s <= 9:
                d = P ** s
                s += 1
                ts = set()
                for k in range(-12, 13):
                    pk = F(P ** k, 1) if k >= 0 else F(1, P ** (-k))
                    t = pk / L
                    if t > 0 and t + F(1) / t <= 7:
                        ts.add(t)
                ts = sorted(ts)
                for n0 in lift_convs(d, L):
                    dmin, ok = min_violation_for_lift(n0, d, L, ts, dmin)
                    if not ok:
                        raise AssertionError(("pure2 fail", L, P, d))

    # Pure Case 2, L >= 7: count bound
    for L in PRIMES23:
        if L < 7:
            continue
        for P in PRIMES23:
            if P == L:
                continue
            s = 1
            while P ** s <= 9:
                d = P ** s
                if not (F(d * (d + 1), 2) < (d - 1) * L):
                    raise AssertionError(("pure2 count fail", L, P, d))
                s += 1
    if dmin > 2:
        dmin = F(2)

    # Conservative class-count / t bound for all pure cases: d <= 9, L <= 23,
    # t + 1/t <= 7, hence d*L <= 207 and t + 1/t + 2 <= 9.
    coeff = F(207 * 207 * 9)
    update_state(state, dmin, coeff)
    print("  [DIRECT] pure-case minimal violation margin =", dmin)

def load_certs(path):
    with gzip.open(path, "rt", encoding="utf-8") as fh:
        raw = json.load(fh)
    return raw

def check_cert(model, cert):
    if not isinstance(cert, list) or len(cert) != 2:
        raise AssertionError("bad certificate shape")
    ub, eq = cert
    n = len(model.names)
    g = [F(0)] * n
    R = F(0)
    for ent in ub:
        if len(ent) != 3:
            raise AssertionError("bad ub entry")
        idx, num, den = ent
        if den <= 0 or num < 0 or idx < 0 or idx >= len(model.ineq):
            raise AssertionError(("bad ub entry values", ent))
        y = F(num, den)
        co, rhs = model.ineq[idx]
        if y:
            R -= y * rhs
            for j, v in co.items():
                g[j] -= y * v
    for ent in eq:
        if len(ent) != 3:
            raise AssertionError("bad eq entry")
        idx, num, den = ent
        if den <= 0 or idx < 0 or idx >= len(model.eq):
            raise AssertionError(("bad eq entry values", ent))
        y = F(num, den)
        co, rhs = model.eq[idx]
        if y:
            R += y * rhs
            for j, v in co.items():
                g[j] += y * v
    if g[0] > 1:
        gd = g[0]
        g = [x / gd for x in g]
        R = R / gd
    err = F(0)
    for j in range(1, n):
        gj = g[j]
        if gj:
            lo, hi = model.domains[j]
            mv = max(F(0), gj * lo, gj * hi)
            err += mv
    return R - err

def coeff_mixed(p, d, q, t):
    return F(p * p * q * q) * (t + F(d * d) / t + 2 * d)

def coeff_marg_side(d, L, t):
    return F((d * L) * (d * L)) * (t + F(1) / t + 2)

def coeff_group_d(d, t):
    return F(d * d) * (t + F(1) / t + 2)


def verify_level3_config(ck, leaves_raw, p, d, q, k, t, Ip_t, Iq_t, e, f, state):
    leaf_map = {}
    for item in leaves_raw:
        if len(item) != 3:
            raise AssertionError("bad level3 item")
        box_arr, ub, eq = item
        bounds = {}
        for ent in box_arr:
            if len(ent) != 5:
                raise AssertionError("bad box entry")
            c, ln, ld, hn, hd = ent
            if ld <= 0 or hd <= 0:
                raise AssertionError("bad box denominator")
            if ln * hd > hn * ld:
                raise AssertionError("empty box")
            bounds[c] = (F(ln, ld), F(hn, hd))
        if set(bounds.keys()) != set(Iq_t):
            raise AssertionError("bad box coordinates")
        kb = box_key(bounds)
        if kb in leaf_map:
            raise AssertionError("duplicate leaf box")
        leaf_map[kb] = (bounds, [ub, eq])
    used = set()

    def rec(bounds, depth):
        kb = box_key(bounds)
        if kb in leaf_map:
            cert = leaf_map[kb][1]
            model = build_level3(p, d, q, t, Ip_t, Iq_t, e, f, bounds)
            dc = check_cert(model, cert)
            if dc <= 0:
                raise AssertionError(("bad level3 certificate", ck, dc))
            update_state(state, dc, coeff_mixed(p, d, q, t))
            if kb in used:
                raise AssertionError("duplicate used box")
            used.add(kb)
            return
        if depth > 40:
            raise AssertionError(("level3 box not covered", ck))
        c = min(sorted(Iq_t), key=lambda cc: (-(bounds[cc][1] - bounds[cc][0]), cc))
        l, h = bounds[c]
        mid = (l + h) / 2
        b1 = dict(bounds)
        b1[c] = (l, mid)
        b2 = dict(bounds)
        b2[c] = (mid, h)
        rec(b1, depth + 1)
        rec(b2, depth + 1)

    for bits in product([0, 1], repeat=len(Iq_t)):
        bounds = {c: ((F(0), F(1)) if bt else (F(-1), F(0)))
                  for c, bt in zip(Iq_t, bits)}
        rec(bounds, 0)
    if used != set(leaf_map.keys()):
        raise AssertionError(("unused/missing level3 boxes", ck))


def verify_rlt_config(ck, trees, p, d, q, k, t, Ip_t, Iq_t, e, f, state):
    if not isinstance(trees, list) or len(trees) != (1 << len(Iq_t)):
        raise AssertionError(("bad rlt root count", ck))
    Ip_set = set(Ip_t)

    def walk(node, ub, pb, depth):
        if depth > 80:
            raise AssertionError(("rlt depth", ck))
        if not isinstance(node, list) or len(node) < 3:
            raise AssertionError(("bad rlt node", ck))
        tag = node[0]
        if tag == "L":
            if len(node) != 3:
                raise AssertionError(("bad rlt leaf", ck))
            cert = [node[1], node[2]]
            model = build_level3_rlt(p, d, q, t, Ip_t, Iq_t, e, f, ub, pb)
            dc = check_cert(model, cert)
            if dc <= 0:
                raise AssertionError(("bad rlt cert", ck, dc))
            update_state(state, dc, coeff_mixed(p, d, q, t))
            return
        if tag != "S" or len(node) != 6:
            raise AssertionError(("bad rlt split", ck))
        code, num, den = node[1], node[2], node[3]
        if den <= 0:
            raise AssertionError(("bad rlt split den", ck))
        val = F(num, den)
        left = node[4]
        right = node[5]
        if code < 100:
            c = code
            if c not in Iq_t:
                raise AssertionError(("bad rlt u code", ck, code))
            l, h = ub[c]
            if not (l < val < h):
                raise AssertionError(("rlt split outside u", ck))
            ub1 = dict(ub); ub1[c] = (l, val)
            ub2 = dict(ub); ub2[c] = (val, h)
            walk(left, ub1, pb, depth + 1)
            walk(right, ub2, pb, depth + 1)
        else:
            rest = code - 100
            c = rest // 31
            b = rest % 31
            if c not in Ip_set or b < 0 or b >= q:
                raise AssertionError(("bad rlt pi code", ck, code))
            l, h = pb[(c, b)]
            if not (l < val < h):
                raise AssertionError(("rlt split outside pi", ck))
            pb1 = dict(pb); pb1[(c, b)] = (l, val)
            pb2 = dict(pb); pb2[(c, b)] = (val, h)
            walk(left, ub, pb1, depth + 1)
            walk(right, ub, pb2, depth + 1)

    for bit_idx, bits in enumerate(product([0, 1], repeat=len(Iq_t))):
        ub = {c: ((F(0), F(1)) if bt else (F(-1), F(0)))
              for c, bt in zip(Iq_t, bits)}
        pb = {(c, b): (F(0), F(1)) for c in Ip_t for b in range(q)}
        walk(trees[bit_idx], ub, pb, 0)


def verify_mixed(certs, state):
    marg = certs["marg"]
    l2 = certs["level2"]
    l3 = certs["level3"]
    l3r = certs["level3_rlt"]
    checked_marg = set()
    checked_l2 = set()
    checked_l3 = set()
    checked_l3r = set()

    for p in (2, 3, 5, 7):
        ds = []
        s = 1
        while p ** s <= 9:
            ds.append(p ** s)
            s += 1
        for d in ds:
            for q in PRIMES23:
                if q == p:
                    continue
                for k in range(-12, 13):
                    pk = F(p ** k, 1) if k >= 0 else F(1, p ** (-k))
                    t = pk / q
                    if not (t > 0 and t + F(1) / t <= 7):
                        continue
                    if not (t >= 2 and t + F(d) / t <= 6):
                        m = mixed_t_direct_margin(t, d)
                        if m > 0:
                            update_state(state, m, coeff_group_d(d, t))
                        continue

                    for Iq in canonical_partitions(d):
                        Ip = frozenset(range(d)) - Iq
                        if not Ip or not Iq:
                            continue
                        mp = partition_kill_margin(d, p, Ip, t)
                        mq = partition_kill_margin(d, q, Iq, t)
                        if mp > 0:
                            update_state(state, mp, coeff_marg_side(d, p, t))
                        if mq > 0:
                            update_state(state, mq, coeff_marg_side(d, q, t))
                        if mp > 0 or mq > 0:
                            continue

                        Ip_t = tuple(sorted(Ip))
                        Iq_t = tuple(sorted(Iq))
                        Ip_set = set(Ip_t)
                        Iq_set = set(Iq_t)
                        es = gen_e(Ip_set, p)
                        fs = normalize_fs(Iq_set, q)

                        e_dc = []
                        for e in es:
                            key = marg_key("p", p, d, q, k, Iq_t,
                                           [e[c] for c in Ip_t])
                            if key in marg:
                                checked_marg.add(key)
                                model = build_marginal(d, p, t, e, Iq_t,
                                                       use_mccormick=(p == 2))
                                dc = check_cert(model, marg[key])
                                if dc <= 0:
                                    raise AssertionError(("bad marg p cert", key, dc))
                                update_state(state, dc, coeff_marg_side(d, p, t))
                                e_dc.append(dc)
                            else:
                                e_dc.append(F(0))

                        f_dc = []
                        for f in fs:
                            key = marg_key("q", p, d, q, k, Iq_t,
                                           [f[c] for c in Iq_t])
                            if key in marg:
                                checked_marg.add(key)
                                model = build_marginal(d, q, t, f, Ip_t,
                                                       use_mccormick=(q == 2))
                                dc = check_cert(model, marg[key])
                                if dc <= 0:
                                    raise AssertionError(("bad marg q cert", key, dc))
                                update_state(state, dc, coeff_marg_side(d, q, t))
                                f_dc.append(dc)
                            else:
                                f_dc.append(F(0))

                        cp = F(p) * t / d
                        cq = F(q) * t / d
                        for ei, e in enumerate(es):
                            if e_dc[ei] > 0:
                                continue
                            cntp = Counter(((c1 + c2) % d, (e[c1] + e[c2]) % p)
                                           for c1 in Ip_t for c2 in Ip_t)
                            for fi, f in enumerate(fs):
                                if f_dc[fi] > 0:
                                    continue
                                cntq = Counter(((c1 + c2) % d, (f[c1] + f[c2]) % q)
                                               for c1 in Iq_t for c2 in Iq_t)
                                killed = False
                                for r in range(d):
                                    bonus = F(d) / t if r == 1 else F(0)
                                    mpv = max([cntp[(r, a)] for a in range(p)] + [0])
                                    val = cp * mpv + bonus
                                    if val > 6:
                                        update_state(state, val - 6,
                                                     coeff_marg_side(d, p, t))
                                        killed = True
                                    mqv = max([cntq[(r, b)] for b in range(q)] + [0])
                                    valq = cq * mqv + bonus
                                    if valq > 6:
                                        update_state(state, valq - 6,
                                                     coeff_marg_side(d, q, t))
                                        killed = True
                                if killed:
                                    continue
                                if p != 2:
                                    raise AssertionError(("unresolved p>2 case",
                                                          p, d, q, k, Ip_t, Iq_t, e, f))
                                ck = config_key(p, d, q, k, Ip_t, Iq_t, e, f)
                                if ck in l2:
                                    checked_l2.add(ck)
                                    m2 = build_level2(p, d, q, t, Ip_t, Iq_t, e, f)
                                    dc2 = check_cert(m2, l2[ck])
                                    if dc2 <= 0:
                                        raise AssertionError(("bad level2 cert", ck, dc2))
                                    update_state(state, dc2, coeff_mixed(p, d, q, t))
                                    continue
                                if ck in l3:
                                    checked_l3.add(ck)
                                    verify_level3_config(ck, l3[ck], p, d, q, k, t,
                                                         Ip_t, Iq_t, e, f, state)
                                elif ck in l3r:
                                    checked_l3r.add(ck)
                                    verify_rlt_config(ck, l3r[ck], p, d, q, k, t,
                                                      Ip_t, Iq_t, e, f, state)
                                else:
                                    raise AssertionError(("missing level3 config", ck))

    if checked_marg != set(marg.keys()):
        raise AssertionError(("unused marginal certs",
                              len(set(marg.keys()) - checked_marg)))
    if checked_l2 != set(l2.keys()):
        raise AssertionError(("unused level2 certs",
                              len(set(l2.keys()) - checked_l2)))
    if checked_l3 != set(l3.keys()):
        raise AssertionError(("unused level3 certs",
                              len(set(l3.keys()) - checked_l3)))
    if checked_l3r != set(l3r.keys()):
        raise AssertionError(("unused level3-rlt certs",
                              len(set(l3r.keys()) - checked_l3r)))
    print("  [LP] verified marginal=%d level2=%d level3_configs=%d level3_rlt_configs=%d" %
          (len(checked_marg), len(checked_l2), len(checked_l3), len(checked_l3r)))

def main():
    assert_ast()
    here = os.path.dirname(os.path.abspath(__file__))
    certs = load_certs(os.path.join(here, "biprime_farkas_certs.json.gz"))
    state = {"bound": F(0), "min_margin": F(1), "witness": None}
    direct_pure_checks(state)
    verify_mixed(certs, state)
    B = state["bound"]
    if B < 0:
        raise AssertionError("negative N0 bound")
    N0 = B.numerator // B.denominator + 1
    print("  [MARGIN] global minimal certified margin =", state["min_margin"])
    print("  [N0] rational bound = %d/%d ; explicit N0 = %d" %
          (B.numerator, B.denominator, N0))
    print("ALL CHECKS PASS (zero float literals/imports).")


if __name__ == "__main__":
    main()
