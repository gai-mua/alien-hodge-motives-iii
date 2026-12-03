"""MUT U0 (rho4, T12.9): HTX Theorem 6.8 on non-tempered Hecke eigensystems of the definite unitary group.

  python -B cap_unitary.py

HTX Thm 6.8 is an identity of Hecke operators on H^0(Sh_{0,n}); its pi-projection is evaluation at any Hecke
eigensystem occurring in H^0(Sh_{0,n}), tempered or not. (a) The constant function: T_p(i) acts by the number of
neighbours, the Gaussian binomial [n, i]_{q}, q = p^2. (b) Arthur shapes (2,1) and (3) with unit-circle twists.
We compute the exact signature of (-1)^{n-1} M and compare with the Lefschetz model (Theorem 9.8).
"""
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "standard conjectures 2.0" / "tools"))
import htx_gram  # noqa: E402


def gauss_binom(n, k, q):
    num = den = 1
    for i in range(k):
        num *= q ** (n - i) - 1
        den *= q ** (i + 1) - 1
    return num // den


def trivial_parameters(n, p):
    """Roots of X^n + sum (-1)^i p^{i(i-1)} a(p^i) X^{n-i} with a(p^i) = [n,i]_{p^2}, normalized by p^{n-1}."""
    X = sp.symbols("X")
    poly = X ** n + sum((-1) ** i * p ** (i * (i - 1)) * gauss_binom(n, i, p * p) * X ** (n - i) for i in range(1, n + 1))
    roots = sp.Poly(poly, X).all_roots()
    return [sp.nsimplify(r) / p ** (n - 1) for r in roots], sp.factor(poly)


def signature(H):
    ev = np.linalg.eigvalsh((H + H.conj().T) / 2)
    tol = 1e-9 * max(1.0, float(np.max(np.abs(ev))))
    return int((ev > tol).sum()), int((ev < -tol).sum())


ok = True
print("(a) constant function on Sh_{0,n}: Satake parameters and signature of (-1)^{n-1} M")
for n in (2, 3, 4, 5):
    for p in (3, 5, 7):
        g, poly = trivial_parameters(n, p)
        gnum = np.array([complex(x) for x in g])
        s = signature((-1) ** (n - 1) * htx_gram.mat(gnum))
        pred = ((n + 1) // 2, n // 2)
        ok &= s == pred
        if p == 3:
            print(f"  n={n}: Hecke polynomial {poly};  gamma = {[sp.nsimplify(x) for x in g]}")
        print(f"     p={p}: signature {s}   Arthur shape ({n}) predicts {pred}")

print("(b) shapes (2,1) and (1,2)-twists, n = 3")
rng = np.random.default_rng(7)
for N in (9.0, 25.0, 49.0):
    for _ in range(3):
        u, v = np.exp(2j * np.pi * rng.random(2))
        g = np.array([u * N ** 0.5, u * N ** -0.5, v])
        s = signature(htx_gram.mat(g))  # (-1)^{n-1} = +1 for n = 3
        ok &= s == (2, 1)
        print(f"  N={N}: signature {s}   predicted (2,1)")
print("ALL PASS" if ok else "FAIL")
