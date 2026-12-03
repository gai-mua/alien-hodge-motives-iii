"""Exact check of the degenerate Lagrange-Bezout identity: for parameters with repetitions (distinct values g_1..g_r with
multiplicities m_1..m_r, the multiset stable under g -> 1/conj(g) via an involution sigma of the distinct values),
    (-1)^{n-1} m(gamma) = W D_m Pi_sigma W^*,   W_{ik} = [P/(x - g_k)]_{i-1}  (n x r),  D_m = diag(m_k),
rank m(gamma) = r, and the signature of (-1)^{n-1} m(gamma) is (r - c, c) with c the number of 2-cycles of sigma.
Exact arithmetic over Q(i): unit-circle values are rational points (a + b i)/c of the unit circle, off-circle pairs are
rho u, u / rho with rho rational. m(gamma) is the normalised matrix of Helm-Tian-Xiao as displayed in the paper; the signature
is read from the exact characteristic polynomial (all roots real, so Descartes' rule of signs is exact).
    python -B bezout_degenerate.py"""
import random
from fractions import Fraction as Fr

import sympy as sp

x = sp.symbols("x")
I = sp.I
CIRCLE = [sp.Rational(3, 5) + sp.Rational(4, 5) * I, sp.Rational(-5, 13) + sp.Rational(12, 13) * I, sp.Rational(8, 17) - sp.Rational(15, 17) * I,
          sp.Rational(-7, 25) - sp.Rational(24, 25) * I, sp.Integer(1), sp.Integer(-1), I, sp.Rational(20, 29) + sp.Rational(21, 29) * I]


def esym(g):
    n = len(g)
    s = [sp.Integer(1)] + [sp.Integer(0)] * n
    for v in g:
        for k in range(n, 0, -1):
            s[k] = sp.expand(s[k] + s[k - 1] * v)
    return s


def qint(r):
    return (-1) ** (r - 1) * r


def mat(g):
    n = len(g)
    s = esym(g)
    M = sp.zeros(n, n)
    for i in range(1, n + 1):
        for j in range(1, n + 1):
            if i <= j:
                M[i - 1, j - 1] = sum(qint(n + i - j - 2 * l) * s[j - i + l] * s[n - l] for l in range(min(i - 1, n - j) + 1))
            else:
                M[i - 1, j - 1] = sum(qint(n + j - i - 2 * l) * s[l] * s[n + j - i - l] for l in range(min(j - 1, n - i) + 1))
    return (M / s[n]).applyfunc(lambda e: sp.expand(sp.radsimp(sp.expand(e))))


def signature(H):
    n = H.shape[0]
    p = sp.Poly(sp.expand((x * sp.eye(n) - H).det()), x)
    cs = [sp.expand(sp.radsimp(sp.expand(c))) for c in p.all_coeffs()]
    assert all(sp.im(c) == 0 for c in cs)
    coeffs = [sp.re(c) for c in cs]
    z = 0
    while coeffs and coeffs[-1] == 0:
        coeffs.pop(); z += 1
    def changes(cs):
        cs = [c for c in cs if c != 0]
        return sum(1 for a, b in zip(cs, cs[1:]) if (a > 0) != (b > 0))
    pos = changes(coeffs)
    deg = len(coeffs) - 1
    neg = changes([c * (-1) ** (deg - k) for k, c in enumerate(coeffs)])
    return pos, neg, z


def main():
    random.seed(5)
    ok, count = True, 0
    for n in range(2, 8):
        for trial in range(4):
            vals, mult, pairs, total = [], [], 0, 0
            circ = random.sample(CIRCLE, len(CIRCLE))
            while total < n:
                room = n - total
                if room >= 2 and random.random() < 0.4:
                    u = circ.pop(); rho = sp.Rational(random.choice([2, 3, 5]), random.choice([1, 7]))
                    mm = random.randint(1, room // 2)
                    vals += [rho * u, u / rho]; mult += [mm, mm]; total += 2 * mm; pairs += 1
                else:
                    mm = random.randint(1, room)
                    vals.append(circ.pop()); mult.append(mm); total += mm
            r = len(vals)
            g = [v for v, mm in zip(vals, mult) for _ in range(mm)]
            m = mat(g)
            P = sp.expand(sp.prod([x - v for v in g]))
            W = sp.zeros(n, r)
            for k in range(r):
                q = sp.Poly(sp.quo(P, x - vals[k], x), x)
                cs = q.all_coeffs()[::-1]
                for i in range(n):
                    W[i, k] = sp.expand(cs[i]) if i < len(cs) else 0
            Pi = sp.zeros(r, r)
            for k in range(r):
                tgt = sp.expand(1 / sp.conjugate(vals[k]))
                j = [jj for jj in range(r) if sp.simplify(vals[jj] - tgt) == 0][0]
                Pi[k, j] = 1
            lhs = ((-1) ** (n - 1) * m).applyfunc(sp.expand)
            rhs = (W * sp.diag(*mult) * Pi * W.H).applyfunc(sp.expand)
            ident = (lhs - rhs).applyfunc(sp.simplify) == sp.zeros(n, n)
            sig = signature(lhs)
            rank = lhs.rank(simplify=True)
            good = ident and rank == r and sig == (r - pairs, pairs, n - r)
            ok &= good
            count += 1
            print(f"n={n} multiplicities {mult} pairs {pairs}: identity {ident}, rank {rank}, signature {sig}")
    print(f"{count} cases;", "ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
