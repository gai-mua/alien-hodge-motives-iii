"""Exact g = 4 spin-flip identity over Q(z): G_4(z + 1/z) = E V(z) F V(z)^T E (MUT T9.2), for the Lean certificate.

  python -B spin_flip_g4_exact.py
Prints the half-curves, V(z) (rows: half-curves; columns: the six S^z = 0 configurations), the sign gauge E, and
checks the identity symbolically. The basis of half-curves is that of AHM II lean/RamanujanHodge.lean (G4)."""
import itertools
import sys
from pathlib import Path

import sympy as sp

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "standard conjectures 2.0" / "tools"))
import tl_gram  # noqa: E402

z = sp.symbols("z", nonzero=True)
g = 4
M = tl_gram.meanders(g)
sector = [s for s in range(2 ** g) if bin(s).count("1") == g // 2]


def vec(a):
    v = {s: 0 for s in sector}
    arcs = [(i, (i + a[i]) % g, (i + a[i]) >= g) for i in range(g) if a[i] > 0]
    for choice in itertools.product((0, 1), repeat=len(arcs)):
        spins = [None] * g
        c = sp.Integer(1)
        for (i, j, seam), ch in zip(arcs, choice):
            spins[i], spins[j] = (0, 1) if ch == 0 else (1, 0)
            c *= 1 if ch == 0 else -1
            if seam:
                c *= z if ch == 0 else 1 / z
        s = sum(b << k for k, b in enumerate(spins))
        v[s] += c
    return [v[s] for s in sector]


V = sp.Matrix([vec(a) for a in M])
full = (1 << g) - 1
F = sp.Matrix(len(sector), len(sector), lambda i, j: 1 if sector[j] == full ^ sector[i] else 0)
T = z + 1 / z
G = sp.Matrix(len(M), len(M), lambda i, j: (-2) ** tl_gram.loops(M[i], M[j], g)[0] * T ** tl_gram.loops(M[i], M[j], g)[1])
R = (V * F * V.T).applyfunc(sp.simplify)
e = [sp.sign(sp.simplify(G[i, 0] / R[i, 0]).subs(z, 3)) for i in range(len(M))]
E = sp.diag(*e)
diff = (G - E * R * E).applyfunc(lambda x: sp.simplify(sp.together(x)))
print("half-curves:", M)
print("sector (bit k = spin up at node k):", sector)
print("V(z) =", V.tolist())
print("E =", e)
print("identity holds:", diff == sp.zeros(len(M), len(M)))
# compare with AHM II's G4 (rows/cols order there): print G to match
print("G =", G.applyfunc(sp.expand).tolist())
