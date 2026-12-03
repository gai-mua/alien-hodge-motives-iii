"""AHM III, section "Even unimodular lattices": exact checks.

  python -B "AHM III/theory/compute/lattices.py"

(1) The Gram matrix of E8 (Bourbaki labelling) has determinant 1, even diagonal and signature (8,0); the hyperbolic
    lattice H^4 and E8(-1) have determinant 1 and signatures (4,4), (0,8).
(2) Over Q the three forms have discriminant 1 and Hasse--Witt invariant 1 at every prime, in agreement with the strata
    {0,4,8} of FT1 for a datum of rank 8 with d = 1 and finite Hasse product 1 (s = 0, 4, 8; s = 2, 6 excluded).
(3) Siegel's mass for even unimodular lattices of rank n = 8k, m(n) = |B_{n/2}|/n * prod_{j<n/2} |B_{2j}|/(4j):
    m(8) = 1/|W(E8)|, and m(16) = 1/(2|W(E8)|^2) + 1/(2^15 16!), the two classes E8+E8 and D16^+.
"""
from fractions import Fraction as Fr
from math import factorial

import sympy as sp

E8 = sp.Matrix([
    [2, -1, 0, 0, 0, 0, 0, 0],
    [-1, 2, -1, 0, 0, 0, 0, 0],
    [0, -1, 2, -1, 0, 0, 0, -1],
    [0, 0, -1, 2, -1, 0, 0, 0],
    [0, 0, 0, -1, 2, -1, 0, 0],
    [0, 0, 0, 0, -1, 2, -1, 0],
    [0, 0, 0, 0, 0, -1, 2, 0],
    [0, 0, -1, 0, 0, 0, 0, 2]])
H = sp.Matrix([[0, 1], [1, 0]])
H4 = sp.diag(H, H, H, H)


def signature(A):
    ev = [complex(e).real for e in A.evalf().eigenvals(multiple=True)]
    return sum(e > 1e-9 for e in ev), sum(e < -1e-9 for e in ev)


def hilbert(a, b, p):
    """Hilbert symbol (a,b)_p for nonzero rationals, p a prime or 0 (= infinity)."""
    a, b = Fr(a), Fr(b)
    if p == 0:
        return -1 if a < 0 and b < 0 else 1
    def split(x):
        n, d = x.numerator * x.denominator, 1
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v, n
    va, ua = split(a)
    vb, ub = split(b)
    if p != 2:
        leg = lambda u: 1 if pow(u % p, (p - 1) // 2, p) == 1 else -1
        s = (-1) ** (va * vb * ((p - 1) // 2) % 2)
        return s * leg(ub) ** vb * leg(ua) ** va
    eps = lambda u: ((u - 1) // 2) % 2
    om = lambda u: ((u * u - 1) // 8) % 2
    e = (eps(ua) * eps(ub) + va * om(ub) + vb * om(ua)) % 2
    return -1 if e else 1


def hasse(diag, p):
    h = 1
    for i in range(len(diag)):
        for j in range(i + 1, len(diag)):
            h *= hilbert(diag[i], diag[j], p)
    return h


def mass(n):
    m = Fr(abs(sp.bernoulli(n // 2))) / n
    for j in range(1, n // 2):
        m *= Fr(abs(sp.bernoulli(2 * j))) / (4 * j)
    return m


def main():
    ok = True
    for name, A, sig in [("E8", E8, (8, 0)), ("H^4", H4, (4, 4)), ("E8(-1)", -E8, (0, 8))]:
        d = A.det()
        even = all(A[i, i] % 2 == 0 for i in range(8))
        s = signature(A)
        print(f"{name}: det {d}, even {even}, signature {s}")
        ok &= d == 1 and even and s == sig
    for s in range(0, 9):
        diag = [1] * (8 - s) + [-1] * s
        disc = (-1) ** s
        h2 = hasse(diag, 2)
        hodd = all(hasse(diag, p) == 1 for p in [3, 5, 7, 11, 13])
        adm = disc == 1 and h2 == 1 and hodd
        print(f"s = {s}: disc {disc}, Hasse_2 {h2}, admissible {adm}")
        ok &= adm == (s % 4 == 0)
    W = 696729600
    print("m(8) =", mass(8), " m(16) =", mass(16))
    ok &= mass(8) == Fr(1, W)
    ok &= mass(16) == Fr(1, 2 * W * W) + Fr(1, 2 ** 15 * factorial(16))
    print("ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
