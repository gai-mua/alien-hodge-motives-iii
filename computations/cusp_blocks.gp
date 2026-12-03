/* MUT: the rational cuspidal Tate blocks of the Theorem B fourfold, W_[pi] = Pet|_K (x) G4(T) up to diagonal congruence,
   K = K_{-8} or K_{-16} in the basis of the columns of P; and the E-forms psi_pi = Pet(w,w) G4(T).
   gp -q cusp_blocks.gp */
G4(T) = [4, T, -2, T^2, -2*T, T; T, 4, -2*T, T, -2, T^2; -2, -2*T, 4, -2, T, -2*T; T^2, T, -2, 4, -2*T, T; -2*T, -2, T, -2*T, 4, -2; T, T^2, -2*T, T, -2, 4];
kron(A, B) = matconcat(matrix(#A, #A, i, j, A[i,j]*B));
diagof(M) = { my(R = qfgaussred(M)); vector(#M, i, R[i,i]); }
hasse(d, p) = { my(e = 1); for(i = 1, #d, for(j = i+1, #d, e *= hilbert(d[i], d[j], p))); e; }
primesof(d) = { my(S = [2]); for(i = 1, #d, my(f = factor(abs(numerator(d[i]))*denominator(d[i]))[,1]); S = setunion(S, Set(f~))); S; }
inv(M) = { my(d = diagof(M), neg = #select(x -> x < 0, d), D = matdet(M), S = primesof(d));
  [#d - neg, neg, core(numerator(D)*denominator(D)), prod(k = 1, #S, hasse(d, S[k])), select(s -> hasse(d, s) == -1, S)]; }
v1 = [0,-1,1,1,-1]~; v2 = [2,0,-1,-1,0]~; u1 = [0,0,1,-1,0]~; u2 = [0,1,0,0,-1]~;
P1 = [v1~*v1, v1~*v2; v2~*v1, v2~*v2]; P2 = [u1~*u1, u1~*u2; u2~*u1, u2~*u2];
print("Pet on K_-8 = ", P1, "  disc ", matdet(P1), "   Pet on K_-16 = ", P2, "  disc ", matdet(P2));
{
foreach([[3, 81, -8, P1, "pi1"], [3, 81, -16, P2, "pi2"], [5, 625, 6, P1, "pi1"], [5, 625, -38, P2, "pi2"]], c,
  my(p = c[1], N = c[2], a = c[3], P = c[4], T = a/sqrtint(N), W = kron(P, G4(T)));
  my(I = inv(W));
  print(c[5], " p=", p, " a=", a, " T=", T, ":  W = Pet(x)G4(T), rank 12: signature (", I[1], ",", I[2], ")  disc ", I[3],
        "  finite Hasse product ", I[4], "  Hasse -1 at ", I[5]);
  print("      det G4(T) = ", factor(numerator(matdet(G4(T)))), " / ", factor(denominator(matdet(G4(T)))),
        "   (4-T^2)^5 = ", (4-T^2)^5 == matdet(G4(T))));
}
/* E-forms: eigenvectors w in K tensor E for the Hecke operator at the second prime above 17 */
{
my(E1 = nfinit(x^2-x-1), E2 = nfinit(x^2-5*x-21));
my(M1 = [1,1;1,0], M2 = [1,-5;-5,4]);
foreach([[M1, P1, x^2-x-1, "pi1", 0], [M2, P2, x^2-5*x-21, "pi2", 0]], c,
  my(f = c[3], M = c[1], P = c[2]);
  my(ev = Mod(x, f), w = matker(M - ev*matid(2))[,1]);
  my(cc = lift(w~ * P * w));
  print(c[4], ": eigenvector coordinates ", lift(w~), "  Pet(w,w) = ", cc, "  norm ", norm(Mod(cc, f)), "  trace ", trace(Mod(cc,f))));
}
quit;
