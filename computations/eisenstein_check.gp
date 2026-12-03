/* MUT R-3: is the Eisenstein Goren-Oort Gram rationally hyperbolic (= cup form on the middle cohomology of (P^1)^g)? */
read("eisenstein_grams.gp");
diagof(M) = { my(R = qfgaussred(M)); vector(#M, i, R[i,i]); }
hasse(d, p) = { my(e = 1); for(i = 1, #d, for(j = i+1, #d, e *= hilbert(d[i], d[j], p))); e; }
primesof(d) = { my(S = [2]); for(i = 1, #d, my(f = factor(abs(numerator(d[i]))*denominator(d[i]))[,1]); S = setunion(S, Set(f~))); S; }
inv(M) = { my(d = diagof(M), neg = #select(x -> x < 0, d), D = matdet(M));
  [#d - neg, neg, core(numerator(D)*denominator(D)), select(s -> hasse(d, s) == -1, primesof(d))]; }
hyp(n) = { my(d = vector(n, i, (-1)^(i+1))); inv(matdiagonal(d)); }
{
  foreach([2,4,6,8], g,
    foreach([3,5,7,9,25], q,
      my(M = mapget(EG, [g,q]), I = inv(M), H = hyp(#M));
      print("g=", g, " q=", q, " n=", #M, "  Gram ", I, "   hyperbolic ", H, "   equal: ", I == H)));
}
quit;
