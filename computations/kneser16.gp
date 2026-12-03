/* AHM III: the Kneser 2-neighbour operator on the definite stratum of even unimodular lattices of rank 8 and 16.
   For an even unimodular lattice L of rank n and x in L with x.x = 0 mod 8, x not in 2L, the 2-neighbour is
   N = L_x + Z x/2, L_x = {v in L : v.x even}; it depends only on the line of x in L/2L, which is isotropic for
   q(v) = v.v/2 mod 2, and every isotropic line arises.  For each of the (2^(n/2-1)+1)(2^(n/2)-1) isotropic lines the
   class of N is decided by the index of its root sublattice (1 for E8+E8, 2 for D16^+, both having 480 roots).
   Output: the matrix of T_2 on the classes, its eigenvalues, the identity m(L) T(L,M) = m(M) T(M,L) for the weights
   m = 1/|O(L)|, and the eigenvalue predicted by an Arthur parameter psi through 2^(n/2-1) tr c_2(psi).
   Run:  gp -q -s 2000000000 kneser16.gp > kneser16.out */
E8 = [2,-1,0,0,0,0,0,0; -1,2,-1,0,0,0,0,0; 0,-1,2,-1,0,0,0,-1; 0,0,-1,2,-1,0,0,0; 0,0,0,-1,2,-1,0,0; 0,0,0,0,-1,2,-1,0; 0,0,0,0,0,-1,2,0; 0,0,-1,0,0,0,0,2];
E8E8 = matconcat([E8, matrix(8, 8); matrix(8, 8), E8]);
/* D16^+ = D16 + Z (1/2,...,1/2), in doubled coordinates */
{
  my(gens = matrix(16, 17), B);
  for (i = 1, 15, gens[i, i] = 2; gens[i + 1, i] = -2);
  gens[15, 16] = 2; gens[16, 16] = 2;
  for (i = 1, 16, gens[i, 17] = 1);
  B = mathnf(gens);
  D16p = B~ * B / 4;
}
if (matdet(D16p) != 1 || matdet(E8E8) != 1, error("not unimodular"));
/* the neighbour of L (Gram G) at x, in coordinates of L; returns its Gram matrix */
neighbour(G, x) = {
  my(n = #G, w = (G * x) % 2, j0 = 0, gens = List(), M, B);
  for (i = 1, n, if (w[i], j0 = i; break));
  for (i = 1, n,
    my(e = vectorv(n, k, k == i));
    if (!w[i], listput(gens, 2 * e), if (i == j0, listput(gens, 4 * e), listput(gens, 2 * e + 2 * vectorv(n, k, k == j0)))));
  listput(gens, x);
  M = Mat(Vec(gens)); B = mathnf(M);
  B~ * G * B / 4;
}
/* lift a class x mod 2 with x.x = 0 mod 4 to x.x = 0 mod 8 */
liftx(G, x) = {
  if ((x~ * G * x) % 8 == 0, return(x));
  my(w = (G * x) % 2);
  for (i = 1, #G, if (w[i], my(y = x + 2 * vectorv(#G, k, k == i)); if ((y~ * G * y) % 8 == 0, return(y))));
  error("no lift");
}
/* the class of an even unimodular lattice of rank 16: 1 = E8+E8, 2 = D16^+ (index of the root sublattice) */
klass(GN) = {
  my(R = qfminim(GN, 2)[3], idx);
  if (#R != 240, error("root count ", 2 * #R));
  idx = matdet(mathnf(R));
  if (idx == 1, 1, if (idx == 2, 2, error("index ", idx)));
}
row(G) = {
  my(n = #G, c = [0, 0], iso = 0);
  forvec(v = vector(n, i, [0, 1]),
    my(x = v~);
    if (x != 0 && (x~ * G * x) % 4 == 0,
      iso++; c[klass(neighbour(G, liftx(G, x)))]++));
  [iso, c];
}
{
  /* rank 8: E8 is alone in its genus; T_2 is the number of neighbours */
  my(n8 = 0);
  forvec(v = vector(8, i, [0, 1]), my(x = v~); if (x != 0 && (x~ * E8 * x) % 4 == 0, n8++));
  print("rank 8: isotropic lines ", n8, "  (2^3+1)(2^4-1) = ", 9 * 15, "  predicted 2^3 tr c_2([7]+[1]) = ", 8 * (1 + sum(i = -3, 3, 2^i)));
  my(r1 = row(E8E8), r2 = row(D16p), T = matrix(2, 2, i, j, [r1[2], r2[2]][i][j]), WE8 = 696729600, o1 = 2 * WE8^2, o2 = 2^15 * 16!);
  print("rank 16: isotropic lines ", r1[1], ", ", r2[1], "   (2^7+1)(2^8-1) = ", 129 * 255);
  print("T_2 (rows E8+E8, D16+; columns: number of neighbours of each class) = ", T);
  print("eigenvalues ", polroots(charpoly(T)), "   charpoly ", factor(charpoly(T)));
  print("|O(E8+E8)| = ", o1, "  |O(D16+)| = ", o2, "  T(L,M)/|O(L)| = T(M,L)/|O(M)|: ", T[1, 2] / o1 == T[2, 1] / o2);
  my(tr0 = 1 + sum(i = -7, 7, 2^i), tau2 = -24, dl = tau2 / 2^(11/2) * (2^(3/2) + 2^(1/2) + 2^(-1/2) + 2^(-3/2)),
     tr1 = dl + sum(i = -3, 3, 2^i) + 1);
  print("predicted 2^7 tr c_2([15]+[1]) = ", 2^7 * tr0, "   predicted 2^7 tr c_2(Delta_11[4]+[7]+[1]) = ", round(2^7 * tr1, &e), "  (error ", e, ")");
  my(ev = vecsort(Vec(apply(r -> round(real(r)), polroots(charpoly(T))))), f = matker(T - 1800)[, 1]);
  print("eigenfunction of 1800: ", f~ / content(f), "   orthogonal to the constants for the mass pairing: ", f[1] / o1 + f[2] / o2 == 0);
  print("ALL PASS: ", ev == vecsort([2^7 * tr0, round(2^7 * tr1)]) && r1[1] == 32895 && r2[1] == 32895 && n8 == 135
                     && T[1, 2] / o1 == T[2, 1] / o2 && f[1] / o1 + f[2] / o2 == 0);
}
quit;
