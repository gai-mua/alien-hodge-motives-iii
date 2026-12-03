/* AHM III: Hecke eigenvalues of the four cuspidal forms of the fourfold at the split primes above 17, 31, 47 and 79, and at the
   inert prime 3, recomputed from the Brandt module of AHM II (library read only from standard conjectures 2.0/gp).
   Run from standard conjectures 2.0 (the library uses relative paths):
     bin/gp64.exe -q -s 4000000000 "../AHM III/theory/compute/split_primes.gp"
   Output: ../AHM III/theory/compute/split_primes.out */
read("gp/s5_brandt_lib.gp");
OUT = "../AHM III/theory/compute/split_primes.out";
T3 = brandt(idealprimedec(F, 3)[1])[1];
K8 = matker(T3 + 8); K16 = matker(T3 + 16);
write(OUT, "classes ", h, "  T3 charpoly ", factor(charpoly(T3)));
{
foreach([17, 31, 47, 79], q,
  my(Ps = idealprimedec(F, q));
  for (k = 1, #Ps,
    my(M = brandt(Ps[k])[1]);
    my(B8 = matsolve(K8~*K8, K8~*M*K8), B16 = matsolve(K16~*K16, K16~*M*K16));
    write(OUT, [q, k, idealnorm(F, Ps[k]), M*T3 == T3*M, vector(h, i, sum(j = 1, h, M[i,j])), charpoly(B8), charpoly(B16),
                polroots(charpoly(B8)), polroots(charpoly(B16))])));
}
write(OUT, "done");
quit;
