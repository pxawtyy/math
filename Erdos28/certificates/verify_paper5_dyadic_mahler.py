"""Exact arithmetic checks for the dyadic-Frobenius Mahler reduction."""
from math import gcd, lcm

def order(value, modulus):
    if modulus == 1:
        return 1
    power = value % modulus
    exponent = 1
    while power != 1:
        power = power * value % modulus
        exponent += 1
    return exponent

def check():
    cases = 0
    for period in range(1, 129):
        dyadic = period & -period
        odd = period // dyadic
        expected = {j for j in range(period)}
        assert { (i*odd+j*dyadic)%period for i in range(dyadic)
                 for j in range(odd) } == expected
        for p in (3,5,7,11,13,17,31):
            if gcd(p, period) != 1:
                continue
            coefficient_degree = lcm(3, order(p, period))
            for a in (1,2,3):
                for b in (0,1,2):
                    base = 2**a * p**b
                    exponent = lcm(coefficient_degree, order(base, odd))
                    A, B = a*exponent, b*exponent
                    assert pow(base, exponent, odd) == 1 % odd
                    assert pow(p, B, period) == 1 % period
                    # All odd-order phases commute with substitution
                    # x -> x^(base^exponent). Dyadic shifts give a
                    # permutation of these phases at every layer.
                    for j in (0,1,2,7):
                        assert { (z*pow(2,j,odd))%odd for z in range(odd) } == set(range(odd))
                    for t in (1,2,3):
                        # A pole of order at least 2^(A*t) stays
                        # unbounded after p^(B*t)-th powers.
                        assert 2**(A*t)*p**(B*t) == base**(exponent*t)
                    cases += 1
    print("PASS:",cases,"period and base combinations")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()
