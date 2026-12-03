/* AHM III: exact orders of vanishing of the eigenvalues of (-1)^{g/2} G_g(T) at the boundary T = 2, g = 2, 4, 6, 8.
   Put T = 2 - s. The characteristic polynomial P(x, s) = sum_k c_k(s) x^k of (-1)^{g/2} G_g(2 - s) is computed exactly:
   for g <= 6 directly, for g = 8 by interpolation in s at s = 0, ..., 4N (N = binom(g, g/2); each entry of G_g has degree at
   most g/2 in T, so c_k has degree at most (g/2)(N - k)), checked at two further points. The Newton polygon of P with
   respect to the s-adic valuation (the lower convex hull of the points (k, ord_s c_k)) has a segment of slope -j and
   horizontal length n_j exactly when n_j roots of P vanish to order j at s = 0 (Puiseux). The output compares n_j with the
   multiplicity m_j = binom(g, g/2 - j) - binom(g, g/2 - j - 1) of the irreducible representation of dimension 2j + 1 of SL_2
   in (C^2)^{(x) g}, and sum_j j m_j with t_g = (2^g - binom(g, g/2))/2.
   Run:  python -B g6_export.py; gp -q -s 2000000000 g_orders.gp > g_orders.out */
read("g_matrices.gp");
ords(P, n) = vector(n + 1, k, my(c = polcoef(P, k - 1, 'x)); if (c == 0, oo, valuation(c, 's)));
/* lower convex hull of (k, v_k), k = 0..n; returns the list [slope, length] of its segments */
hull(v) = {
  my(n = #v - 1, pts = List(), res = List(), i = 1);
  for (k = 0, n, if (v[k + 1] != oo, listput(pts, [k, v[k + 1]])));
  while (i < #pts,
    my(best = i + 1, sl = (pts[i + 1][2] - pts[i][2]) / (pts[i + 1][1] - pts[i][1]));
    for (j = i + 2, #pts, my(t = (pts[j][2] - pts[i][2]) / (pts[j][1] - pts[i][1])); if (t <= sl, sl = t; best = j));
    listput(res, [sl, pts[best][1] - pts[i][1]]); i = best);
  Vec(res);
}
mult(g, j) = binomial(g, g/2 - j) - if (g/2 - j - 1 >= 0, binomial(g, g/2 - j - 1), 0);
{
foreach([2, 4, 6, 8], g,
  my(F = eval(Str("G", g)), sg = (-1)^(g/2), N = binomial(g, g/2), P);
  if (g <= 6,
    P = charpoly(sg * F(2 - 's), 'x),
    my(D = (g/2) * N, S = vector(D + 1, i, i - 1), C = vector(D + 1, i, charpoly(sg * F(2 - S[i]), 'x, 4)));
    P = sum(k = 0, N, polinterpolate(S, vector(D + 1, i, polcoef(C[i], k, 'x)), 's) * 'x^k);
    foreach([D + 1, 3*D + 7], s0, if (subst(P, 's, s0) != charpoly(sg * F(2 - s0), 'x, 4), error("interpolation check failed at ", s0)));
    print("g = 8: interpolation through ", D + 1, " points, checked at s = ", D + 1, " and ", 3*D + 7));
  my(H = hull(ords(P, N)), n = vector(g/2 + 1), t = (2^g - binomial(g, g/2)) / 2);
  foreach(H, h, if (denominator(h[1]) != 1, error("fractional slope ", h[1])); n[-h[1] + 1] += h[2]);
  print("g = ", g, ": Newton polygon segments [slope, length] = ", H);
  print("   number n_j of eigenvalues vanishing to order j = 0..", g/2, ": ", n);
  print("   multiplicities m_j of Sym^{2j} in (C^2)^(x)g:       ", vector(g/2 + 1, j, mult(g, j - 1)), "   equal: ", n == vector(g/2 + 1, j, mult(g, j - 1)));
  print("   sum_j j n_j = ", sum(j = 0, g/2, j * n[j + 1]), "   t_g = ", t, "   ord_s det = ", valuation(polcoef(P, 0, 'x), 's));
  my(c0 = polcoef(P, 0, 'x), c1 = polcoef(P, 1, 'x), v0 = valuation(c0, 's), v1 = valuation(c1, 's));
  print("   least eigenvalue = kappa s^", v0 - v1, " + O(s^", v0 - v1 + 1, "), kappa = ", -polcoef(c0, v0, 's) / polcoef(c1, v1, 's), " = ", factor(-polcoef(c0, v0, 's) / polcoef(c1, v1, 's)));
);
}
quit;
