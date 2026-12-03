/* AHM III: endomorphism lattices of the two supersingular elliptic curves in characteristic 11 and the Brandt matrices.
   For B = B_{11,infty} take the maximal orders computed by alginit for the presentations (-1,-11) and (-3,-11); their unit
   groups have orders 4 and 6, so they are End(E_1728) and End(E_0). For each, count the elements of reduced norm n = 1..7,
   and compare with B(l)_{ii} * |Aut E_i| for the primes l = 2, 3, 5, 7, the Brandt matrices computed from the modular
   polynomials Phi_l over F_{11^2} (supersingular invariants j = 1728, 0, in this order).
   Run:  gp -q -s 400000000 ss_theta.gp > ss_theta.out */
nrdgram(A) = {
  my(n = 4, E = matid(n), N(x) = algnorm(A, x));
  matrix(n, n, a, b, N(E[,a] + E[,b]) - N(E[,a]) - N(E[,b]));
}
counts(A, B) = { my(G = nrdgram(A)); 2 * Vec(qfrep(G, B, 1)); }   /* number of x with nrd(x) = 1..B (G is the Gram of 2 nrd) */
A1 = alginit(nfinit(t), [-1, -11]); A2 = alginit(nfinit(t), [-3, -11]);
c1 = counts(A1, 7); c2 = counts(A2, 7);
print("End(E_1728) via (-1,-11): reduced-norm counts n = 1..7: ", c1, "   disc of 2nrd Gram: ", matdet(nrdgram(A1)));
print("End(E_0)    via (-3,-11): reduced-norm counts n = 1..7: ", c2, "   disc of 2nrd Gram: ", matdet(nrdgram(A2)));
J = [Mod(1728, 11), Mod(0, 11)];
brandt(l) = {
  my(h = 2, B = matrix(h, h), P = polmodular(l));
  for (i = 1, h,
    my(f = substvec(P, ['x, 'y], [J[i], 'Y]) * ffgen([11, 2], 'w)^0, fa = factor(f));
    for (k = 1, #fa~, if (poldegree(fa[k,1]) != 1, error("root outside F_121"));
      my(r = -polcoef(fa[k,1], 0) / polcoef(fa[k,1], 1), c = select(t -> J[t] == r, [1..h]));
      if (#c != 1, error("root not supersingular"));
      B[i, c[1]] += fa[k,2]));
  B;
}
aut = [4, 6];
ok = (c1[1] == 4 && c2[1] == 6);
{
foreach([2, 3, 5, 7], l, my(B = brandt(l));
  print("B(", l, ") = ", B, "   row sums ", vector(2, i, B[i,1] + B[i,2]), "   B_11*4 = ", B[1,1]*4, " vs ", c1[l],
        "   B_22*6 = ", B[2,2]*6, " vs ", c2[l], "   B_12*6 = ", B[1,2]*6, " = B_21*4 = ", B[2,1]*4);
  ok = ok && B[1,1]*4 == c1[l] && B[2,2]*6 == c2[l] && B[1,2]*6 == B[2,1]*4);
}
print(if (ok, "ALL PASS", "FAIL"));
quit;
