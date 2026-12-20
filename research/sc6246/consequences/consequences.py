"""Exact rational checks of two consequences of Theorem 1.1 (Section 10 and Corollary 1.3).
Python standard library only. Run: python3 -I consequences.py
(A) Spectral gap of the transfer matrix on the spatial torus (2L)^3:
    Delta_L >= kappa/4 - (log(2P) + 4 log L + 2 kappa)/L >= 2.1e-6 for all L >= 2^28.
(B) For all integers L >= 4*10^7:  P L^4 exp(-kappa(L/4 - 2)) < 10^-4, hence |D(beta,L)| < 10^-4.
"""
from fractions import Fraction as F
from math import factorial
P = 983370240
kappa = F(1, 10**5)
assert P == 96 * F(6246, 10000) * 2 * (2 * 10**5 + 2 * 4 * 10**6)

def log2_upper():
    # log 2 = sum_{k>=1} 1/(k 2^k); tail after n terms <= 1/((n+1) 2^n)
    n = 60
    s = sum(F(1, k * 2**k) for k in range(1, n + 1))
    return s + F(1, (n + 1) * 2**n)

def exp_lower(x, n=400):
    # partial sum of a positive series is a lower bound for x >= 0
    term = s = F(1)
    for k in range(1, n + 1):
        term = term * x / k
        s += term
    return s

l2 = log2_upper()
assert l2 < F(6931472, 10**7)
# (A) g(L) = (log(2P) + 4 log L + 2 kappa)/L has g'(L) = (4 - numerator)/L^2 < 0 once numerator > 4,
# so its sup over L >= 2^28 is attained at L = 2^28.  log(2P) <= 31 log 2 because 2P < 2^31.
assert 2 * P < 2**31
L0 = 2**28
logL0 = 28 * l2
g0 = (31 * l2 + 4 * logL0 + 2 * kappa) / L0
assert 31 * l2 + 4 * logL0 + 2 * kappa > 4          # ensures g decreasing on [L0, inf)
gap_lower = kappa / 4 - g0
assert gap_lower >= F(21, 10**7)
print("(A) Delta_L >= kappa/4 - g(L) >= %.6e >= 2.1e-6 for all L >= 2^28; liminf >= kappa/4 = 2.5e-6" % float(gap_lower))
# also D <= 1 at L >= 2^28 so that e^D - 1 <= 2D (taken from the certified uniform bound 8.34e-159)
# (B) envelope f(L) = P L^4 exp(-kappa(L/4-2)) is decreasing for L > 16/kappa = 1.6e6.
L1 = 4 * 10**7
assert L1 > 16 / kappa
x = kappa * (F(L1, 4) - 2)
env = P * F(L1)**4 / exp_lower(x)
assert env < F(1, 10**4)
print("(B) envelope at L = 4e7 <= %.6e < 1e-4; envelope decreasing for L > 1.6e6" % float(env))
