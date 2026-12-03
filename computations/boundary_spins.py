"""AHM III, section "Orders of vanishing at the boundary": the singular directions of V_g(z) at the boundary are the spins.

  python -B "AHM III/theory/compute/boundary_spins.py"

For g = 2, 4, 6, 8 the twisted singlet matrix V_g(z) of Definition def:spin is built from the half-curves, a half-curve being
determined by its set of left end-nodes (each left end-node is matched with the first node to its right, cyclically, that
balances the arc). Checks and output:
(1) the Laurent identity (-1)^{g/2} G_g(z + 1/z) = V_g(1/z) V_g(z)^T, with G_g computed from the loops of the diagrams D(a, b),
    at z = 2 and z = 3/5 in exact arithmetic;
(2) at z = exp(i theta), theta = 10^-8 and 10^-9, with 60 digits: the singular values of V_g(z) and their local orders
    log(sigma(theta)/sigma(theta/10))/log 10,
    grouped by the nearest integer j; the dimension of each group; and the distance of the span of the right singular vectors
    of each group from the eigenspace of the total spin S^2 = sum_{a<b} P_ab - g(g-4)/4 with eigenvalue j(j+1) on the
    balanced configurations (P_ab exchanges the spins at a and b).
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb

import mpmath as mp


def half_curves(g):
    out = []
    for lefts in combinations(range(g), g // 2):
        ls = set(lefts)
        arcs, stack, ok = [], [], True
        # walk twice round the circle; a left end-node opens, a right end-node closes the last open arc
        seen, pushed = set(), set()
        for step in range(2 * g):
            x = step % g
            if x in ls:
                if x not in pushed:
                    stack.append(x)
                    pushed.add(x)
            else:
                if stack and x not in seen:
                    l = stack.pop()
                    arcs.append((l, x))
                    seen.update((l, x))
        if len(arcs) == g // 2 and len(seen) == g:
            out.append(tuple(sorted(arcs)))
    assert len(out) == comb(g, g // 2), (g, len(out))
    return out


def configs(g):
    return [s for s in range(2 ** g) if bin(s).count("1") == g // 2]   # bit a = 1: spin up at node a


def coeff(arcs, s, z):
    c = 1
    for l, r in arcs:
        ul, ur = (s >> l) & 1, (s >> r) & 1
        if ul == ur:
            return 0
        c *= 1 if ul else -1
        if r < l:                               # the arc crosses the seam
            c *= z if ul else 1 / z
    return c


def V(g, z):
    H, S = half_curves(g), configs(g)
    return [[coeff(a, s, z) for s in S] for a in H]


def loops(g, a, b):
    """numbers (m0, mT) of contractible and winding loops of D(a, b): follow arcs alternately, tracking the lift."""
    pa, pb = {}, {}
    for (l, r) in a:
        pa[l], pa[r] = (r, (r - l) % g), (l, -((r - l) % g))
    for (l, r) in b:
        pb[l], pb[r] = (r, (r - l) % g), (l, -((r - l) % g))
    seen, m0, mT = set(), 0, 0
    for start in range(g):
        if start in seen:
            continue
        x, disp, use_a = start, 0, True
        while True:
            seen.add(x)
            y, d = (pa if use_a else pb)[x]
            disp += d
            x, use_a = y, not use_a
            if x == start and use_a:
                break
        if disp == 0:
            m0 += 1
        else:
            mT += 1
    return m0, mT


def G(g, T):
    H = half_curves(g)
    out = []
    for a in H:
        row = []
        for b in H:
            m0, mT = loops(g, a, b)
            row.append((-2) ** m0 * T ** mT)
        out.append(row)
    return out


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def main():
    ok = True
    for g in (2, 4, 6, 8):
        for z in (Fr(2), Fr(3, 5)):
            lhs = [[(-1) ** (g // 2) * x for x in r] for r in G(g, z + 1 / z)]
            rhs = matmul(V(g, 1 / z), transpose(V(g, z)))
            ok &= lhs == rhs
        print(f"g = {g}: Laurent identity at z = 2, 3/5: {ok}")
    mp.mp.dps = 60
    theta = mp.mpf(10) ** -8
    for g in (2, 4, 6, 8):
        z = mp.expj(theta)
        M = mp.matrix(V(g, z))
        U, Sg, Vh = mp.svd_c(M)
        n = len(Sg)
        Sg2 = mp.svd_c(mp.matrix(V(g, mp.expj(theta / 10))), compute_uv=False)
        s1, s2 = sorted(Sg[k] for k in range(n)), sorted(Sg2[k] for k in range(n))
        rank = {k: sorted(range(n), key=lambda i: Sg[i]).index(k) for k in range(n)}
        orders = [mp.log(s1[rank[k]] / s2[rank[k]]) / mp.log(10) for k in range(n)]
        S = configs(g)
        idx = {s: k for k, s in enumerate(S)}
        cas = mp.matrix(n, n)
        for k, s in enumerate(S):
            for a, b in combinations(range(g), 2):
                if ((s >> a) & 1) != ((s >> b) & 1):
                    t = s ^ (1 << a) ^ (1 << b)
                    cas[idx[t], k] += 1
                else:
                    cas[k, k] += 1
            cas[k, k] -= mp.mpf(g * (g - 4)) / 4
        groups = {}
        for k in range(n):
            j = int(mp.nint(orders[k]))
            ok &= abs(orders[k] - j) < mp.mpf("1e-6")
            groups.setdefault(j, []).append(k)
        dims = [len(groups.get(j, [])) for j in range(g // 2 + 1)]
        mult = [comb(g, g // 2 - j) - (comb(g, g // 2 - j - 1) if g // 2 - j - 1 >= 0 else 0) for j in range(g // 2 + 1)]
        ok &= dims == mult
        dist = []
        for j in range(g // 2 + 1):
            W = mp.matrix(n, len(groups[j]))
            for c, k in enumerate(groups[j]):
                for i in range(n):
                    W[i, c] = mp.conj(Vh[k, i])
            R = cas * W - j * (j + 1) * W
            dist.append(mp.mnorm(R, 1))
        ok &= max(dist) < mp.mpf("1e-6")
        print(f"g = {g}: orders of the singular values grouped: dimensions {dims}, multiplicities m_j {mult}; "
              f"|(S^2 - j(j+1)) W_j| = {[mp.nstr(d, 3) for d in dist]}")
    print("ALL PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
