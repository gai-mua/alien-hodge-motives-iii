/* AHM III: the second-order motive of supersingular elliptic curves. For primes p, the supersingular j-invariants in F_{p^2},
   their weights w = |Aut E|/2, the mass identity sum 1/w = (p-1)/12, the Brandt matrix B(2) from the modular polynomial
   Phi_2 (B_{ij} = multiplicity of j_k among the roots of Phi_2(j_i, Y)), its symmetry B_{ij} w_j = B_{ji} w_i (self-adjointness for the counting pairing), and the
   comparison char(B(2)) = (x - 3) * char(T_2 | S_2(Gamma_0(p))).
   Run:  gp -q "AHM III/theory/compute/ss_brandt.gp"     Output: ss_brandt.out next to this file (path set below). */
OUT = "../AHM III/theory/compute/ss_brandt.out";
sspoly(p) = { my(m = (p - 1)/2); sum(i = 0, m, binomial(m, i)^2 * 'l^i); }
ssj(p) = {
  my(g = ffgen([p, 2], 'w), H = sspoly(p) * g^0, L = [], fa = factor(H));
  for (k = 1, #fa~, if (poldegree(fa[k,1]) != 1, error("nonlinear factor"));
    my(la = -polcoef(fa[k,1], 0) / polcoef(fa[k,1], 1));
    my(j = 256*(la^2 - la + 1)^3 / (la^2*(la - 1)^2));
    if (!setsearch(Set(L), j), L = concat(L, [j])));
  L;
}
wt(j, p) = if (j == 0, 3, if (j == 1728, 2, 1));
brandt2(J, p) = {
  my(h = #J, B = matrix(h, h), P2 = polmodular(2));
  for (i = 1, h,
    my(f = substvec(P2, ['x, 'y], [J[i], 'Y]), fa = factor(f));
    for (k = 1, #fa~, if (poldegree(fa[k,1]) != 1, error("root outside F_p^2"));
      my(r = -polcoef(fa[k,1], 0) / polcoef(fa[k,1], 1), c = select(t -> J[t] == r, [1..h]));
      if (#c != 1, error("root not supersingular"));
      B[i, c[1]] += fa[k,2]));
  B;
}
{
foreach([11, 23, 37, 43, 67, 101], p,
  my(J = ssj(p), h = #J, w = vector(h, i, wt(J[i], p)), B = brandt2(J, p));
  my(mass = sum(i = 1, h, 1/w[i]));
  my(sym = (B * matdiagonal(w) == (B * matdiagonal(w))~));
  my(mf = mfinit([p, 2], 1), T2 = mfheckemat(mf, 2), cB = charpoly(B), cM = charpoly(T2));
  write(OUT, [p, h, J, w, mass, mass == (p - 1)/12, B, sym, factor(cB), factor(cM), cB == ('x - 3) * cM, vecmax(abs(real(polroots(cM)))), vecmax(abs(real(polroots(cM)))) < 2*sqrt(2),
                 vecmax(abs(imag(polroots(cM))))]));
}
write(OUT, "done");
quit;
