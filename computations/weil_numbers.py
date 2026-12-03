"""AHM III, section "Weil numbers of weight one and rank two": exact checks of the table of isogeny classes over F_p, p <= 5.

  python -B "AHM III/theory/compute/weil_numbers.py"

Waterhouse's theorem for q = p: a with |a| <= 2 sqrt p and (p does not divide a, or a = 0, or p = 2 and a = +-2, or p = 3 and
a = +-3). Checks: the classes listed in the paper, the powers (1 +- i)^4 = -4 and ((3 +- sqrt(-3))/2)^6 = -27, and that the
ordinary Weil numbers have p split in Q(pi) (the two roots have p-adic valuations 0 and 1: p divides the norm p exactly once
and not the trace).
"""
import sympy as sp


def classes(p):
    out = []
    for a in range(-2 * int(p ** 0.5) - 2, 2 * int(p ** 0.5) + 3):
        if a * a > 4 * p:
            continue
        if a % p != 0 or a == 0 or (p == 2 and abs(a) == 2) or (p == 3 and abs(a) == 3):
            out.append(a)
    return out


def main():
    ok = True
    expect = {2: ([1, -1], [0, 2, -2]), 3: ([1, -1, 2, -2], [0, 3, -3]), 5: ([1, -1, 2, -2, 3, -3, 4, -4], [0])}
    for p, (ordi, ss) in expect.items():
        cl = classes(p)
        o = sorted(a for a in cl if a % p != 0)
        s = sorted(a for a in cl if a % p == 0)
        print(p, "ordinary", [(a, a * a - 4 * p) for a in o], "supersingular", s)
        ok &= o == sorted(ordi) and s == sorted(ss)
    i = sp.I
    ok &= sp.expand((1 + i) ** 4) == -4 and sp.expand((1 - i) ** 4) == -4
    w = (3 + sp.sqrt(-3)) / 2
    ok &= sp.simplify(sp.expand(w ** 6)) == -27 and sp.simplify(sp.expand(((3 - sp.sqrt(-3)) / 2) ** 6)) == -27
    print("ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
