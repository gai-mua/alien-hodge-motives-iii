/* AHM III: generators of the primes above 17, 31, 47, 79 of F = Q(zeta_16)^+ = Q(y), y^4 - 4y^2 + 2 = 0, in the order of
   idealprimedec (the order used in split_primes.gp and split_eigen.gp). Output: split_gens.out */
F = bnfinit(y^4 - 4*y^2 + 2, 1);
{
foreach([17, 31, 47, 79], q,
  my(Ps = idealprimedec(F, q));
  for (k = 1, #Ps, my(g = nfbasistoalg(F, bnfisprincipal(F, Ps[k])[2]));
    write("split_gens.out", [q, k, lift(g), norm(g), Ps[k].gen[2]])));
}
quit;
