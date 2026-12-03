/* AHM III: the spectrum of G4(T) and the would-be rational cuspidal blocks of the fourfold at the inert prime 11.
   (1) factor the characteristic polynomial of G4(T) over Q(T); eigenvalues at T = 2 cos(phi).
   (2) invariants of Pet|_K (x) G4(T) for T = a/121, a = -238 (pi_1) and -42 (pi_2), as for p = 3, 5 in cusp_blocks.gp.
   Run:  gp -q g4_spectrum.gp     Output on stdout (saved as g4_spectrum.out). */
G4(T) = [4, T, -2, T^2, -2*T, T; T, 4, -2*T, T, -2, T^2; -2, -2*T, 4, -2, T, -2*T; T^2, T, -2, 4, -2*T, T; -2*T, -2, T, -2*T, 4, -2; T, T^2, -2*T, T, -2, 4];
kron(A, B) = matconcat(matrix(#A, #A, i, j, A[i,j]*B));
diagof(M) = { my(R = qfgaussred(M)); vector(#M, i, R[i,i]); }
hasse(d, p) = { my(e = 1); for(i = 1, #d, for(j = i+1, #d, e *= hilbert(d[i], d[j], p))); e; }
primesof(d) = { my(S = [2]); for(i = 1, #d, my(f = factor(abs(numerator(d[i]))*denominator(d[i]))[,1]); S = setunion(S, Set(f~))); S; }
inv(M) = { my(d = diagof(M), neg = #select(x -> x < 0, d), D = matdet(M), S = primesof(d));
  [#d - neg, neg, core(numerator(D)*denominator(D)), prod(k = 1, #S, hasse(d, S[k])), select(s -> hasse(d, s) == -1, S)]; }
cp = charpoly(G4('T), 'x);
print("charpoly G4(T) = ", factor(cp));
print("det G4(T) = ", factor(matdet(G4('T))));
print("trace G4(T) = ", trace(G4('T)));
v1 = [0,-1,1,1,-1]~; v2 = [2,0,-1,-1,0]~; u1 = [0,0,1,-1,0]~; u2 = [0,1,0,0,-1]~;
P1 = [v1~*v1, v1~*v2; v2~*v1, v2~*v2]; P2 = [u1~*u1, u1~*u2; u2~*u1, u2~*u2];
{
foreach([[3, -8, P1, "pi1"], [3, -16, P2, "pi2"], [5, 6, P1, "pi1"], [5, -38, P2, "pi2"], [11, -238, P1, "pi1"], [11, -42, P2, "pi2"]], c,
  my(p = c[1], a = c[2], T = a/p^2, W = kron(c[3], G4(T)), I = inv(W), G = G4(T));
  print(c[4], " p=", p, " a=", a, " T=", T, "  eigenvalues of G4(T): ", apply(r -> round(r*10^6)/10^6, polroots(subst(cp, 'T, T))),
        "  4N-a^2 = ", factor(4*p^4 - a^2), "  core = ", core(4*p^4 - a^2));
  print("      rank-12 block: signature (", I[1], ",", I[2], ")  disc ", I[3], "  finite Hasse product ", I[4], "  Hasse -1 at ", I[5],
        "  det G4 = (4-T^2)^5: ", matdet(G) == (4 - T^2)^5, "  core(det G4) = ", core(numerator(matdet(G))*denominator(matdet(G)))));
}
/* the margin of positivity (Corollary g4-margin) at T = -238/121 */
{ my(T = -238/121, u = -T, lo = (2-u)^2*(2+u)/(u^2+3*u+8), ev = vecmin(real(polroots(subst(cp, 'T, T)))));
  print("margin at T = -238/121: least eigenvalue ", ev, "  lower bound ", 1.*lo, "  upper bound ", 2.*lo, "  inside: ", lo <= ev && ev <= 2*lo); }
/* the trivial parameter T = (N+1)/sqrt N = 82/9 at p = 3 and 626/25 at p = 5: signature of G4 */
foreach([82/9, 626/25, 14642/121], T, my(d = diagof(G4(T))); print("T = ", T, ": signature of G4(T) (", #select(x -> x > 0, d), ",", #select(x -> x < 0, d), ")"));
quit;
