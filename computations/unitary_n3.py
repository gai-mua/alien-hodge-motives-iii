"""Exact n = 3 unitary data at the trivial parameters gamma = (q, 1, 1/q), q = p^2: the normalised HTX matrix m(gamma)
(AHM II formula, read only), the Lagrange matrix U, the reversal Pi, and U Pi U^T; exact rational arithmetic.

  python -B unitary_n3.py
"""
import sys
from pathlib import Path

import sympy as sp

sys.dont_write_bytecode = True
q = sp.symbols("q", positive=True)
g = [q, sp.Integer(1), 1 / q]
n = 3
s = [sp.Integer(1)] + [sp.Integer(0)] * n
for x in g:
    for k in range(n, 0, -1):
        s[k] = s[k] + s[k - 1] * x
qint = lambda r: sum(sp.Integer(-1) ** (r - 1 - 2 * k) for k in range(r)) if r > 0 else 0
M = sp.zeros(n, n)
for i in range(1, n + 1):
    for j in range(1, n + 1):
        if i <= j:
            M[i - 1, j - 1] = sum(qint(n + i - j - 2 * l) * s[j - i + l] * s[n - l] for l in range(min(i - 1, n - j) + 1))
        else:
            M[i - 1, j - 1] = sum(qint(n + j - i - 2 * l) * s[l] * s[n + j - i - l] for l in range(min(j - 1, n - i) + 1))
M = (M / s[n]).applyfunc(sp.simplify)
U = sp.zeros(n, n)
for k in range(n):
    others = [g[j] for j in range(n) if j != k]
    X = sp.symbols("X")
    P = sp.Poly(sp.prod([X - o for o in others]), X)
    co = P.all_coeffs()[::-1]
    for i in range(n):
        U[i, k] = co[i]
Pi = sp.Matrix([[0, 0, 1], [0, 1, 0], [1, 0, 0]])
R = (U * Pi * U.T).applyfunc(sp.simplify)
print("s =", s)
print("(-1)^(n-1) m =", ((-1) ** (n - 1) * M).applyfunc(sp.factor).tolist())
print("U =", U.applyfunc(sp.factor).tolist())
print("U Pi U^T =", R.applyfunc(sp.factor).tolist())
print("equal:", sp.simplify((-1) ** (n - 1) * M - R) == sp.zeros(n, n))
for p in (3, 5):
    A = ((-1) ** (n - 1) * M).subs(q, p * p)
    print(f"p={p}: matrix {A.tolist()}  eigen-signs {[sp.sign(e) for e in sp.Matrix(A).eigenvals()]}  det {sp.factor(A.det())}")
print("det U =", sp.factor(U.det()), "   det((-1)^(n-1) m) =", sp.factor(((-1) ** (n - 1) * M).det()))
