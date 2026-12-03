/* AHM III: exact Hecke eigenvalues of the cuspidal forms pi_1 (Hecke field Q(sqrt 5)) and pi_2 (Q(sqrt 109)) of the fourfold at
   the four primes above 17, 31, 47 and 79, normalised by a_{P2 above 17}(pi_1) = phi, phi^2 = phi + 1, and
   a_{P2 above 17}(pi_2) = xi, xi^2 = 5 xi + 21 (the eigenvectors w_1, w_2 of the text). Also: the products a_P a_{P'} for the
   pairs of primes exchanged by the element of order two of Gal(F/Q), and the Ramanujan margins 4 N(P) - a^2 at all real places.
   Run from standard conjectures 2.0:
     bin/gp64.exe -q -s 4000000000 "../AHM III/theory/compute/split_eigen.gp"
   Output: ../AHM III/theory/compute/split_eigen.out */
read("gp/s5_brandt_lib.gp");
OUT = "../AHM III/theory/compute/split_eigen.out";
T3 = brandt(idealprimedec(F, 3)[1])[1];
K8 = matker(T3 + 8); K16 = matker(T3 + 16);
blk(M, K) = matsolve(K~*K, K~*M*K);
P17 = idealprimedec(F, 17);
B8 = blk(brandt(P17[2])[1], K8); B16 = blk(brandt(P17[2])[1], K16);
/* eigenvectors over the Hecke fields */
ph = Mod(t, t^2 - t - 1); xi = Mod(t, t^2 - 5*t - 21);
v1 = matker(B8 - ph*matid(2))[,1]; v2 = matker(B16 - xi*matid(2))[,1];
eig(B, v) = { my(w = B*v, i = if (v[1] != 0, 1, 2)); w[i]/v[i]; }
check(B, v, l) = B*v == l*v;
s2 = nfgaloisconj(F)[1];   /* y -> -y, the element of order two */
write(OUT, "sigma^2: y -> ", s2);
{
foreach([17, 31, 47, 79], q,
  my(Ps = idealprimedec(F, q), L1 = vector(#Ps), L2 = vector(#Ps));
  for (k = 1, #Ps,
    my(M = brandt(Ps[k])[1], C8 = blk(M, K8), C16 = blk(M, K16));
    L1[k] = eig(C8, v1); L2[k] = eig(C16, v2);
    if (!check(C8, v1, L1[k]) || !check(C16, v2, L2[k]), write(OUT, "NOT AN EIGENVECTOR at ", q, " ", k)));
  my(partner = vector(#Ps, k, my(Q = nfgaloisapply(F, s2, Ps[k])); select(j -> idealval(F, Q, Ps[j]) > 0, [1..#Ps])[1]));
  for (k = 1, #Ps,
    my(a = L1[k], b = L2[k], N = idealnorm(F, Ps[k]));
    write(OUT, [q, k, partner[k], lift(a), lift(b), lift(a*L1[partner[k]]), lift(b*L2[partner[k]]),
      vecmin(real(apply(r -> 4*N - r^2, [subst(lift(a), t, (1+sqrt(5))/2), subst(lift(a), t, (1-sqrt(5))/2)]))),
      vecmin(real(apply(r -> 4*N - r^2, [subst(lift(b), t, (5+sqrt(109))/2), subst(lift(b), t, (5-sqrt(109))/2)])))])));
}
write(OUT, "done");
quit;
