/* AHM III: order of vanishing of the least eigenvalue of (-1)^{g/2} G_g(T) at the boundary T = 2 of the tempered interval, g = 2, 4, 6, 8.
   For eps = 10^-2, 10^-3, 10^-4 compute lambda_min(2 - eps) with 60 significant digits, and the local exponents
   log(lambda(eps1)/lambda(eps2)) / log(eps1/eps2).   Run:  python -B g6_export.py; gp -q g_margin.gp > g_margin.out */
default(realprecision, 80);
read("g_matrices.gp");
lmin(G) = vecmin(qfjacobi(G)[1]);
{
foreach([2, 4, 6, 8], g,
  my(F = eval(Str("G", g)), s = (-1)^(g/2), E = [10^-2, 10^-3, 10^-4], L = vector(3, k, lmin(s * F(2 - E[k]) * 1.)));
  print("g = ", g, ": lambda_min at 2 - eps for eps = 1e-2, 1e-3, 1e-4: ", apply(x -> precision(x, 8), L),
        "   local exponents: ", precision(log(L[1]/L[2]) / log(10), 6), ", ", precision(log(L[2]/L[3]) / log(10), 6));
);
}
quit;
