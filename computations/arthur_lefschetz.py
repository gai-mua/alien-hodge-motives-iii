"""MUT R-1/R-3 checks: Arthur–Lefschetz signatures and the Eisenstein reflection.

  python -B "AHM III/theory/compute/arthur_lefschetz.py"

Imports the AHM II Temperley–Lieb tool read-only (no bytecode is written into the AHM II tree).

(Q) Quaternionic family. For the trivial representation of the definite inner form the Satake parameters are
    {N^{1/2}, N^{-1/2}} at the inert prime, so T = (N+1)/N^{1/2} > 2 (Arthur parameter S_2 at every real place).
    MUT predicts: the Goren–Oort Gram (-1)^{g/2} G_g(T) has the Hodge–Riemann signature of the middle cohomology
    of (P^1)^g, i.e. of the Lefschetz sl_2 on V_2^{(x)g} (Arthur SL_2 = Lefschetz sl_2).
(U) Unitary family. For an Arthur parameter (+)_i phi_i [x] S_{m_i} with phi_i tempered, the Satake parameters form
    strings gamma_i * N^{(m_i-1)/2 - j}; the duality involution sigma reverses each string, so U Pi_sigma U^* has
    signature (sum ceil(m_i/2), sum floor(m_i/2)) = HR signature of the Lefschetz model (x)_i H^*(P^{m_i-1})^{(x)2}.
"""
import itertools
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
SC2 = Path(__file__).resolve().parents[3] / "standard conjectures 2.0" / "tools"
sys.path.insert(0, str(SC2))
import tl_gram  # noqa: E402


def sig(A, tol=1e-9):
    ev = np.linalg.eigvalsh((A + A.conj().T) / 2)
    return int((ev > tol).sum()), int((ev < -tol).sum()), int((abs(ev) <= tol).sum())


def lefschetz_middle_signature(strings):
    """HR signature on the middle degree of a product of Lefschetz modules, for the (-1)^{d/2}-twisted cup form.

    `strings` lists sl_2 irreducible dimensions; the middle-degree weight-0 vectors of (x) V_{m} decompose into
    irreducibles V_{2j+1}; the vector of V_{2j+1} in middle degree is L^j (primitive), sign (-1)^j."""
    # character of the tensor product: multiset of weights
    weights = {0: 1}
    for m in strings:
        new = {}
        for w, c in weights.items():
            for k in range(m):
                ww = w + (m - 1) - 2 * k
                new[ww] = new.get(ww, 0) + c
        weights = new
    # multiplicity of V_{2j+1} = mult(weight 2j) - mult(weight 2j+2)
    pos = neg = 0
    top = max(weights)
    for j in range(0, top // 2 + 1):
        mult = weights.get(2 * j, 0) - weights.get(2 * j + 2, 0)
        if j % 2 == 0:
            pos += mult
        else:
            neg += mult
    return pos, neg


def check_quaternionic():
    print("(Q) quaternionic: signature of (-1)^{g/2} G_g(T), T = (N+1)/sqrt(N)  vs  Lefschetz HR on V_2^{(x)g}")
    ok = True
    for g in (2, 4, 6, 8, 10):
        pred = lefschetz_middle_signature([2] * g)
        row = []
        for N in (9, 25, 81, 625, 2401):
            T = (N + 1) / math.sqrt(N)
            _, G = tl_gram.gram(g, T)
            s = sig((-1) ** (g // 2) * G)
            row.append(f"N={N}:{s[:2]}")
            ok &= (s[0], s[1]) == pred and s[2] == 0
        print(f"  g={g:2d}  predicted {pred}  " + "  ".join(row))
    return ok


def lagrange_U(gam):
    n = len(gam)
    U = np.zeros((n, n), complex)
    for k in range(n):
        others = [gam[j] for j in range(n) if j != k]
        coeffs = np.atleast_1d(np.poly(others))[::-1]  # ascending
        U[:, k] = coeffs
    return U


def duality_perm(gam, tol=1e-9):
    n = len(gam)
    P = np.zeros((n, n))
    for k in range(n):
        target = 1 / np.conj(gam[k])
        j = min(range(n), key=lambda j: abs(gam[j] - target))
        assert abs(gam[j] - target) < tol * max(1, abs(target))
        P[k, j] = 1
    return P


def check_unitary(rng):
    print("(U) unitary: signature of U Pi_sigma U^* on Arthur parameters (+) phi_i [x] S_{m_i}")
    ok = True
    N = 7.0
    shapes = [(1,), (2,), (3,), (4,), (5,), (1, 1, 1), (2, 1), (3, 1), (2, 2), (3, 2), (4, 1, 1), (3, 3), (5, 2), (2, 2, 2)]
    for shape in shapes:
        gam = []
        for m in shape:
            phase = np.exp(2j * np.pi * rng.random())
            gam += [phase * N ** ((m - 1) / 2 - j) for j in range(m)]
        U = lagrange_U(gam)
        H = U @ duality_perm(gam) @ U.conj().T
        s = sig(H / np.linalg.norm(H))
        pred = (sum((m + 1) // 2 for m in shape), sum(m // 2 for m in shape))
        lef = (sum(lefschetz_middle_signature([m, m])[0] for m in shape),
               sum(lefschetz_middle_signature([m, m])[1] for m in shape))
        ok &= (s[0], s[1]) == pred == lef and s[2] == 0
        print(f"  shape {shape!s:10s} n={len(gam)}  signature {s[:2]}  predicted {pred}  Lefschetz (P^(m-1))^2 {lef}")
    return ok


def g4_exact(T):
    t = Fraction(T)
    rows = [
        [4, t, -2, t**2, -2 * t, t],
        [t, 4, -2 * t, t, -2, t**2],
        [-2, -2 * t, 4, -2, t, -2 * t],
        [t**2, t, -2, 4, -2 * t, t],
        [-2 * t, -2, t, -2 * t, 4, -2],
        [t, t**2, -2 * t, t, -2, 4],
    ]
    return [[Fraction(x) for x in r] for r in rows]


def det_exact(A):
    A = [r[:] for r in A]
    n = len(A)
    d = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None:
            return Fraction(0)
        if p != i:
            A[i], A[p] = A[p], A[i]
            d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return d


def squarefree_part(fr):
    num, den = fr.numerator * fr.denominator, 1
    sign = -1 if num < 0 else 1
    num = abs(num)
    out = 1
    p = 2
    while p * p <= num:
        while num % (p * p) == 0:
            num //= p * p
        if num % p == 0:
            out *= p
            num //= p
        p += 1
    return sign * out * num


def check_theorem_B():
    print("(B) Theorem B fourfold: discriminant of the 6x6 Tate block vs the Frobenius field Q(sqrt(a^2 - 4N))")
    ok = True
    data = {3: (81, [-8, -16]), 5: (625, [6, -38])}
    for p, (N, alist) in data.items():
        root = int(math.isqrt(N))
        for a in alist + [N + 1]:
            T = Fraction(a, root)
            d = det_exact(g4_exact(T))
            sf_det = squarefree_part(d)
            sf_field = squarefree_part(Fraction(4 * N - a * a))
            tag = "Eisenstein" if a == N + 1 else "cusp"
            same = sf_det == sf_field
            ok &= same
            print(f"  p={p} {tag:10s} a={a:5d}  T={T}  det G4 sqfree={sf_det:6d}   4N-a^2 sqfree={sf_field:6d}  equal={same}")
    print("  dimension identity: dim Tate^2 = 30 = C(4,2) * h(B') = 6 * 5 (h = 1 Eisenstein + 4 cusp)")
    return ok


if __name__ == "__main__":
    rng = np.random.default_rng(20261130)
    r1 = check_quaternionic()
    r2 = check_unitary(rng)
    r3 = check_theorem_B()
    print("ALL PASS" if (r1 and r2 and r3) else "FAIL")
# PARI/GP scripts in this directory are computations, not plots.
