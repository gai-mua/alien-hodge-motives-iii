"""AHM III, sections "Kneser neighbours in rank sixteen" and "The Niemeier lattices": exact checks.

  python -B "AHM III/theory/compute/niemeier.py"

(1) Siegel's mass in rank 24 equals the sum of 1/|O(L)| over the 24 Niemeier lattices, with |O(L)| = |W(R)| |G1| |G2| from the
    table of Conway--Sloane (Ch. 16, Table 16.1) and |O(Leech)| = |Co_0|.
(2) The 24 standard parameters of Chenevier--Lannes (Theorem E) as transcribed in the paper: each has dimension 24, and its
    infinitesimal character is {+-11, ..., +-1, 0, 0}, the one of the trivial representation of SO_24; the parameter of rank 16
    has dimension 16 and character {+-7, ..., +-1, 0, 0}.
(3) The eigenvalues of the Kneser operators as polynomials in p: c_n(p) = p^{n/2-1} tr c_p([n-1]+[1]) for n = 8, 16, 24; the
    non-trivial eigenvalue of Theorem A equals p^7 tr c_p(Delta_11[4]+[7]+[1]); at p = 2 Theorem A gives the matrix computed by
    kneser16.gp; and the eigenvalue exceeds the tempered bound 16 p^7 for 3 <= p < 10^4 (the paper proves it for all p >= 3).
"""
from fractions import Fraction as Fr
from math import factorial as fact

import sympy as sp

W = {"A": lambda n: fact(n + 1), "D": lambda n: 2 ** (n - 1) * fact(n),
     "E": lambda n: {6: 51840, 7: 2903040, 8: 696729600}[n]}
# root system, components, |G1|, |G2|   (Conway--Sloane, Table 16.1)
NIEMEIER = [
    ("D24", [("D", 24)], 1, 1), ("D16E8", [("D", 16), ("E", 8)], 1, 1), ("E8^3", [("E", 8)] * 3, 1, 6),
    ("A24", [("A", 24)], 2, 1), ("D12^2", [("D", 12)] * 2, 1, 2), ("A17E7", [("A", 17), ("E", 7)], 2, 1),
    ("D10E7^2", [("D", 10), ("E", 7), ("E", 7)], 1, 2), ("A15D9", [("A", 15), ("D", 9)], 2, 1), ("D8^3", [("D", 8)] * 3, 1, 6),
    ("A12^2", [("A", 12)] * 2, 2, 2), ("A11D7E6", [("A", 11), ("D", 7), ("E", 6)], 2, 1), ("E6^4", [("E", 6)] * 4, 2, 24),
    ("A9^2D6", [("A", 9), ("A", 9), ("D", 6)], 2, 2), ("D6^4", [("D", 6)] * 4, 1, 24), ("A8^3", [("A", 8)] * 3, 2, 6),
    ("A7^2D5^2", [("A", 7), ("A", 7), ("D", 5), ("D", 5)], 2, 4), ("A6^4", [("A", 6)] * 4, 2, 12),
    ("A5^4D4", [("A", 5)] * 4 + [("D", 4)], 2, 24), ("D4^6", [("D", 4)] * 6, 3, 720), ("A4^6", [("A", 4)] * 6, 2, 120),
    ("A3^8", [("A", 3)] * 8, 2, 1344), ("A2^12", [("A", 2)] * 12, 2, 95040), ("A1^24", [("A", 1)] * 24, 1, 244823040)]
CO0 = 8315553613086720000


def mass(n):
    m = Fr(abs(sp.bernoulli(n // 2))) / n
    for j in range(1, n // 2):
        m *= Fr(abs(sp.bernoulli(2 * j))) / (4 * j)
    return m


# parameters: ("1", d) = [d]; ("D", w, d) = Delta_w[d]; ("S",) = Sym^2 Delta_11; ("DD", w, v, d) = Delta_{w,v}[d]
def P(s):
    out = []
    for t in s.split("+"):
        t = t.strip()
        if t == "S":
            out.append(("S",))
        elif t.startswith("D") and "," in t:
            w, rest = t[1:].split(",")
            v, d = rest.split("[")
            out.append(("DD", int(w), int(v), int(d.rstrip("]"))))
        elif t.startswith("D"):
            w, d = t[1:].split("[")
            out.append(("D", int(w), int(d.rstrip("]"))))
        else:
            out.append(("1", int(t.strip("[]"))))
    return out


THEOREM_E = [
    "[23]+[1]", "S+[21]", "D21[2]+[1]+[19]", "S+D19[2]+[17]", "D21[2]+D17[2]+[1]+[15]", "D19[4]+[1]+[15]",
    "S+D19[2]+D15[2]+[13]", "S+D17[4]+[13]", "D17[6]+[1]+[11]", "D21[2]+D15[4]+[1]+[11]", "D21,13[2]+D17[2]+[1]+[11]",
    "S+D19[2]+D15[2]+D11[2]+[9]", "S+D17[4]+D11[2]+[9]", "S+D15[6]+[9]", "D15[8]+[1]+[7]", "D21[2]+D17[2]+D11[4]+[1]+[7]",
    "D19[4]+D11[4]+[1]+[7]", "D21,9[2]+D15[4]+[1]+[7]", "S+D19[2]+D11[6]+[5]", "S+D19,7[2]+D15[2]+D11[2]+[5]",
    "D21[2]+D11[8]+[1]+[3]", "D21,5[2]+D17[2]+D11[4]+[1]+[3]", "S+D11[10]+[1]", "D11[12]"]


def weights(param):
    """the eigenvalues of the infinitesimal character, doubled (to stay integral)."""
    out = []
    for t in param:
        if t[0] == "1":
            out += [d for d in range(t[1] - 1, -t[1], -2)]
        elif t[0] == "S":
            out += [22, 0, -22]
        else:
            ws = [t[1], -t[1]] if t[0] == "D" else [t[1], -t[1], t[2], -t[2]]
            d = t[-1]
            out += [w + k for w in ws for k in range(d - 1, -d, -2)]
    return sorted(out)


def dim(param):
    return sum({"1": 1, "S": 3, "D": 2, "DD": 4}[t[0]] * (t[-1] if t[0] != "S" else 1) for t in param)


def tempered(param):
    return all((t[0] in ("1",) and t[1] == 1) or (t[0] == "S") or (t[0] in ("D", "DD") and t[-1] == 1) for t in param)


def main():
    ok = True
    tot = Fr(0)
    for name, comps, g1, g2 in NIEMEIER:
        w = 1
        for t, n in comps:
            w *= W[t](n)
        tot += Fr(1, w * g1 * g2)
    tot += Fr(1, CO0)
    print(f"m(24) = {mass(24)}; sum over the 24 Niemeier lattices equal: {tot == mass(24)}")
    ok &= tot == mass(24) and len(NIEMEIER) + 1 == 24
    target24 = sorted([2 * k for k in range(-11, 12) if k != 0] + [0, 0])
    target16 = sorted([2 * k for k in range(-7, 8) if k != 0] + [0, 0])
    good = [dim(P(s)) == 24 and weights(P(s)) == target24 for s in THEOREM_E]
    print(f"Theorem E: {len(THEOREM_E)} parameters, distinct {len(set(THEOREM_E)) == 24}, dimension 24 and character of the trivial "
          f"representation: {all(good)}; tempered ones: {[s for s in THEOREM_E if tempered(P(s))]}")
    ok &= all(good) and len(set(THEOREM_E)) == 24 and not any(tempered(P(s)) for s in THEOREM_E)
    r16 = P("D11[4]+[7]+[1]")
    print(f"rank 16: Delta_11[4]+[7]+[1] has dimension {dim(r16)}, character of the trivial representation: {weights(r16) == target16}")
    ok &= dim(r16) == 16 and weights(r16) == target16
    p, tau = sp.symbols("p tau", positive=True)
    def tr_one(d):
        return sum(p ** sp.Rational(d - 1 - 2 * k, 2) for k in range(d))
    def tr_delta(d):            # Delta_11[d]: Satake parameters tau(p) p^{-11/2} times those of [d]
        return tau * p ** sp.Rational(-11, 2) * tr_one(d)
    c = lambda n: sum(p ** k for k in range(n - 1)) + p ** (n // 2 - 1)
    for n in (8, 16, 24):
        e = sp.simplify(p ** (n // 2 - 1) * (tr_one(n - 1) + 1) - c(n))
        print(f"c_{n}(p) = p^{n // 2 - 1} tr c_p([{n - 1}]+[1]): {e == 0}")
        ok &= e == 0
    lam_A = c(16) - (1 + p + p ** 2 + p ** 3) * (1 + p ** 11 - tau)
    lam_psi = sp.expand(p ** 7 * (tr_delta(4) + tr_one(7) + 1))
    print(f"Theorem A eigenvalue = p^7 tr c_p(Delta_11[4]+[7]+[1]): {sp.expand(lam_A - lam_psi) == 0}")
    ok &= sp.expand(lam_A - lam_psi) == 0
    T2 = sp.Matrix([[c(16), 0], [0, c(16)]]).subs(p, 2) + 15 * sp.Rational(1 + 2 ** 11 + 24, 691) * sp.Matrix([[-405, 286], [405, -286]])
    kneser = sp.Matrix([[14670, 12870], [18225, 20025]])    # columns: neighbours of E8+E8 and of D16^+ (kneser16.gp)
    print(f"Theorem A at p = 2 (tau(2) = -24), columns E8+E8, D16^+: {T2.tolist()}; equals kneser16.gp: {T2 == kneser}")
    ok &= T2 == kneser
    viol = []
    for q in sp.primerange(3, 10 ** 4):
        s4 = 1 + q + q * q + q ** 3
        lo = c(16).subs(p, q) - s4 * (1 + q ** 11) - 2 * sp.sqrt(sp.Integer(q)) ** 11 * s4
        if not sp.N(lo - 16 * q ** 7, 40) > 0:
            viol.append(q)
    print(f"lambda_p > 16 p^7 for 3 <= p < 10^4, using only |tau(p)| <= 2 p^(11/2): {not viol}")
    ok &= not viol
    # (4) Theorem A at the primes p <= 13: tau(p) from the q-expansion of Delta, k_p, the neighbour counts, the eigenvalue lambda_p,
    # the ratio lambda_p / (16 p^7), and Ramanujan's congruence tau(p) = 1 + p^11 mod 691, which the integrality of N_p requires.
    M = 14
    prod_ = [1] + [0] * M
    for m in range(1, M + 1):
        for _ in range(24):
            for k in range(M, m - 1, -1):
                prod_[k] -= prod_[k - m]
    tau_ = lambda n: prod_[n - 1]
    for q in (2, 3, 5, 7, 11, 13):
        s4 = 1 + q + q * q + q ** 3
        kq = Fr(s4 * (1 + q ** 11 - tau_(q)), 691)
        lam = c(16).subs(p, q) - 691 * kq
        integral = kq.denominator == 1 and (1 + q ** 11 - tau_(q)) % 691 == 0
        ok &= integral and lam == q ** 7 * 0 + tau_(q) * s4 + sum(q ** k for k in range(4, 11)) + q ** 7
        print(f"p = {q}: tau = {tau_(q)}, k_p = {kq}, N_p(E8+E8, D16+) = {405 * kq}, N_p(D16+, E8+E8) = {286 * kq}, "
              f"lambda_p = {lam}, lambda_p/(16 p^7) = {float(lam / (16 * q ** 7)):.3f}, 691 | 1 + p^11 - tau(p): {integral}")
    print("ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
