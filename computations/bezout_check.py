"""Check Lemma 9.x (s_n m_ij = Bez(P, xP')_{i-1,n-j}, with Bez(A,B) = (A(x)B(y)-A(y)B(x))/(x-y)) and the Lagrange-Bezout
identity (-1)^{n-1} m = U Pi_sigma U^* at random sigma-stable parameters, n <= 7.   python -B bezout_check.py"""
import sys
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "standard conjectures 2.0" / "tools"))
import htx_gram  # noqa: E402

rng = np.random.default_rng(3)
ok = True
for n in range(2, 8):
    for trial in range(5):
        # sigma-stable parameters: pairs (r u, u / r) off the circle and fixed points on the circle
        k = rng.integers(0, n // 2 + 1)
        g = []
        for _ in range(k):
            u = np.exp(2j * np.pi * rng.random()); r = 0.5 + 2 * rng.random()
            g += [r * u, u / r]
        while len(g) < n:
            g.append(np.exp(2j * np.pi * rng.random()))
        g = np.array(g)
        P = np.poly(g)[::-1]                      # ascending coefficients p_0..p_n
        Q = np.array([c * P[c] for c in range(n + 1)])
        B = np.zeros((n, n), complex)
        for a in range(n + 1):
            for b in range(n + 1):
                if a > b:
                    coef = P[a] * Q[b] - P[b] * Q[a]
                    for t in range(a - b):
                        B[b + t, b + a - b - 1 - t] += coef
        s = htx_gram.esym(g)
        m = htx_gram.mat(g)
        lhs = s[n] * m
        rhs = np.array([[B[i, n - 1 - j] for j in range(n)] for i in range(n)])
        e1 = np.max(np.abs(lhs - rhs))
        U = np.zeros((n, n), complex)
        for kk in range(n):
            U[:, kk] = np.atleast_1d(np.poly(np.delete(g, kk)))[::-1]
        Pi = np.zeros((n, n))
        for kk in range(n):
            target = 1 / np.conj(g[kk]); jj = int(np.argmin(np.abs(g - target))); Pi[kk, jj] = 1
        e2 = np.max(np.abs((-1) ** (n - 1) * m - U @ Pi @ U.conj().T))
        ok &= e1 < 1e-8 * max(1, np.max(np.abs(rhs))) and e2 < 1e-8 * max(1, np.max(np.abs(m)))
    print(f"n={n}: last errors {e1:.1e}, {e2:.1e}")
print("ALL PASS" if ok else "FAIL")
