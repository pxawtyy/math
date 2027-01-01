"""Rational algebra for the simultaneous Boolean tail barrier."""
import ast
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
import sympy as sp

if not __debug__:
    raise RuntimeError("assertions required")
for node in ast.walk(ast.parse(Path(__file__).read_text(encoding='utf-8'))):
    assert not isinstance(node,ast.Constant) or type(node.value).__name__!='float'
    for field in ('id','name','module','attr','asname'):
        assert not set(str(getattr(node,field,'')).split('.')) & {'float','float64','numpy','scipy'}

def zero(x):
    assert sp.cancel(x)==0,x

t,z,p,q,h,s2,s3,eta=sp.symbols("t z p q h s2 s3 eta")
P=2/t-1
zero(P**2-(4/t**2-2*P-1))
# Induction for binomial coefficients, and the ratio lower bound.
j=sp.symbols("j")
zero(4*(j+1)**3-(2*j+1)**2*(j+2)-(3*j+2))
zero((2*j+1)/(2*j+2)-j/(j+1)-1/(2*j+2))
zero(p*p+q*q-(q-q*q/2-p)**2-(p*q*(2-q)+q**3*(1-q/4)))
assert Q(3,4096)<Q(1,1000)
assert Q(3+24*25,4096)<Q(1,4)
assert (3+24*26)**2<2*(3+24*25)**2
a,b=Q(1999,1000),Q(2001,1000)
assert a-Q(1,1000)-Q(1,2)>1 and b+1+Q(1,2)<4
assert (a-1)**2>Q(1,4) and (4-b)**2>Q(1,4)
assert a-Q(2,1000)>1 and b+1+Q(3,4)<4
zero(p*(1-p)*q**2+q*(1-q)*p**2-p*q*(p+q-2*p*q))
assert Q(17,6)*Q(30,1000)<Q(1,2)
x,u,v,m=sp.symbols("x u v m")
zero(x+2*u+2*v+m-sp.Rational(2,3)*(3*u+3*m+3*v+3*m)+3*m-x)
assert (a*a-b/1000)/2>1
assert b/2000<Q(1,100) and (Q(1,3)+Q(1,100))*b<1
mu=2+h
J=(mu**2-s2)/2
Delta=s2-h**2
zero(mu-J/2-1-Delta/4)
mass=mu-2*J*((1-eta)/3+eta)+eta*J+(1-eta)*J/6
zero(mass.subs(eta,Delta/(2*J))-1)
m2=mu**2-s2+mu
m3=mu**3-3*mu*s2+2*s3+3*(mu**2-s2)+mu
zero(-m2+5*mu-4-Delta)
zero(m3-9*m2+24*mu-16-(4*h+h**3-3*h*s2+2*s3))
zero(-m3+6*m2-9*mu+4-(-4*h-3*h**2-h**3+3*(1+h)*s2-2*s3))
print("polynomial identities and uniform rational constants PASS")

# Independent finite regression for the diagonal terms and alternating signs.
probs=[Q(1)]+[Q(2*comb(2*i,i),4**i) for i in range(1,129)]
for n in range(1,len(probs)):
    d=Q(0) if n%2 else probs[n//2]
    w=[probs[i]*probs[n-i] for i in range((n+1)//2)]+[d]
    assert sum(w)==2-probs[n]+d-d*d/2
    assert sum(x*x for x in w)>=(sum(w)-2)**2
    assert d<=2*probs[n]
probs=[Q(1,3),Q(2,7),Q(3,4),Q(1),Q(0),Q(4,9),Q(7,8)]
for r in [Q(1,3),Q(5,7),Q(13,14)]:
    def series(k,x):
        return sum(v**k*x**i for i,v in enumerate(probs))
    terms=[(i+j,probs[i]*(probs[j] if j!=i else 1))
           for i,j in combinations(range(len(probs)),2)]
    terms.extend((2*i,p) for i,p in enumerate(probs))
    for power,x in [(1,-r),(2,r)]:
        assert sum(v**power*x**n for n,v in terms)==(
            series(power,x)**2/2+series(power,x*x)-series(2*power,x*x)/2)
print("diagonals and parity regression PASS")

# The cubic estimate and the endpoint of the ratio test.
a0=sp.symbols("a0")
zero((4+sp.Rational(14,3)*a0+a0**2)**2
     -sp.Rational(15,2)*(1+a0)**2*(2+a0)
     -(1-a0/6-2*a0**2/9+11*a0**3/6+a0**4))
assert 1-Q(1,6)-Q(2,9)>0 and Q(11,6)>Q(1,6)+Q(2,9)
zero(1-a0**2*(2-a0)-(1-a0)*(1+a0-a0**2))
assert 3**2*2>4**2
assert Q(5,12)>Q(16,25)**2
print("cubic concentration PASS")
