/* MUT R-3: rational invariants of the Goren-Oort Tate blocks of the Theorem B fourfold (p = 3, 5).
   gp -q hasse_invariants.gp      (PARI/GP 2.17) */
G4(T) = [4, T, -2, T^2, -2*T, T; T, 4, -2*T, T, -2, T^2; -2, -2*T, 4, -2, T, -2*T; \
         T^2, T, -2, 4, -2*T, T; -2*T, -2, T, -2*T, 4, -2; T, T^2, -2*T, T, -2, 4];
diagof(M) = { my(R = qfgaussred(M)); vector(#M, i, R[i,i]); }
hasse(d, p) = { my(e = 1); for(i = 1, #d, for(j = i+1, #d, e *= hilbert(d[i], d[j], p))); e; }
primesof(d) = { my(S = [2]); for(i = 1, #d, my(f = factor(abs(numerator(d[i]))*denominator(d[i]))[,1]); S = setunion(S, Set(f~))); S; }
report(name, M) = {
  my(d = diagof(M), S = primesof(d), neg = #select(x -> x < 0, d));
  print(name, ": signature (", #d - neg, ",", neg, ")  disc sqfree ", core(numerator(matdet(M))*denominator(matdet(M))),
        "  Hasse_inf ", (-1)^(neg*(neg-1)/2));
  print("    Hasse at finite primes: ", vector(#S, k, [S[k], hasse(d, S[k])]));
}
H3 = matdiagonal([1,-1,1,-1,1,-1]);
report("3H (H^4((P^1)^4) cup form)", H3);
report("p=3 Eisenstein G4(82/9)", G4(82/9));
report("p=5 Eisenstein G4(626/25)", G4(626/25));
report("p=3 cusp a=-8  G4(-8/9)", G4(-8/9));
report("p=3 cusp a=-16 G4(-16/9)", G4(-16/9));
report("p=5 cusp a=6   G4(6/25)", G4(6/25));
report("p=5 cusp a=-38 G4(-38/25)", G4(-38/25));
/* generic Eisenstein: p inert in the quartic field, N = p^4, T = (N+1)/p^2 */
eis(q) = {
  my(N = q^4, M = G4((N+1)/q^2), d = diagof(M), S = primesof(d), neg = #select(x -> x < 0, d));
  print("p=", q, " Eisenstein: sign (", 6-neg, ",", neg, ")  disc ", core(numerator(matdet(M))*denominator(matdet(M))),
        "  finite Hasse = -1 at ", select(s -> hasse(d, s) == -1, S), "   (3H: sign (3,3), disc -1, Hasse -1 at [2])");
}
for(k = 2, 8, eis(prime(k)));
quit;
