/* AHM III: characteristic polynomials of G_g(T), g = 2, 4, 6, 8, factored over Q(T); determinants; signatures of (-1)^{g/2} G_g(T)
   at sample points; ranks at T = +-2 compared with the Catalan numbers.
   Run:  python -B g6_export.py; gp -q g_spectra.gp > g_spectra.out */
read("g_matrices.gp");
sig(M) = { my(d = qfgaussred(M), n = #M, D = vector(n, i, d[i,i])); [#select(x -> x > 0, D), #select(x -> x < 0, D)]; }
catalan(k) = binomial(2*k, k)/(k + 1);
{
foreach([2, 4, 6, 8], g,
  my(G = eval(Str("G", g)), n = #G('T), t = (2^g - binomial(g, g/2))/2);
  print("g = ", g, ": size ", n, ", t_g = ", t);
  if (g <= 6, print("  charpoly factors: ", factor(charpoly(G('T), 'x))));
  my(D = matdet(G('T)));
  print("  det = ", factor(D), "   det^2 == (T^2-4)^(2 t_g): ", D^2 == ('T^2 - 4)^(2*t));
  foreach([-5/2, -1/2, 0, 3/2, 5/2, 82/9], T0, print("  T = ", T0, ": signature of (-1)^(g/2) G = ", sig((-1)^(g/2) * G(T0))));
  foreach([2, -2], T0, print("  T = ", T0, ": rank ", matrank(G(T0)), "   Catalan C_(g/2) = ", catalan(g/2)));
);
}
quit;
