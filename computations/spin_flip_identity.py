"""MUT FT8 check: G_g(z + 1/z) = E V(z) F V(z)^T E for real z (F = global spin flip on the S^z = 0 sector).

  python -B spin_flip_identity.py

On the unit circle V(1/z) = conj V(z) and the identity is AHM II's (-1)^{g/2} G = V V^*  (definite, tempered).
Off the circle (z = q real, the Arthur S_2 / Eisenstein point) it exhibits G as congruent to F, which on the
S^z = 0 sector is the complement involution e_I <-> e_{I^c}: the cup form on the middle cohomology of (P^1)^g.
"""
import sys
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "standard conjectures 2.0" / "tools"))
import tl_gram  # noqa: E402

ok = True
for g in (2, 4, 6, 8, 10):
    M = tl_gram.meanders(g)
    sector = [s for s in range(2 ** g) if bin(s).count("1") == g // 2]
    idx = {s: k for k, s in enumerate(sector)}
    full = (1 << g) - 1
    F = np.zeros((len(sector), len(sector)))
    for s in sector:
        F[idx[s], idx[full ^ s]] = 1
    for q in (3.0, 9.0, 0.2, 25.0):
        phi = -1j * np.log(q)  # exp(i phi) = q
        V = np.array([[tl_gram.spin_vector(a, g, phi)[s] for s in sector] for a in M])
        _, G = tl_gram.gram(g, q + 1 / q)
        R = V @ F @ V.T
        e = np.sign((G[0] / R[0]).real)
        res = np.max(np.abs(G - np.outer(e, e) * R)) / np.max(np.abs(G))
        rank = np.linalg.matrix_rank(V)
        ok &= res < 1e-9 and rank == len(sector) == len(M)
        print(f"g={g:2d} q={q:5}: #half-curves={len(M):4d} dim S^z=0 = {len(sector):4d} rank V = {rank:4d}  rel.residual {res:.1e}")
print("ALL PASS" if ok else "FAIL")
