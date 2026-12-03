/* AHM III: the Brandt matrix of the fourfold at the inert prime (11), used in tab:hecke; the loop of gp/s5_more.gp of
   AHM II restricted to p = 11 (the only prime of that loop whose computation finished).
   Run from standard conjectures 2.0 (reads its Brandt library read only; writes nothing there):
     bin/gp64.exe -q -s 4000000000 "../AHM III/theory/compute/brandt_11.gp" > "../AHM III/theory/compute/brandt_11.out" */
read("gp/s5_brandt_lib.gp");
ug = vector(h, j, units1(reps[j][1]));
T3 = brandt(idealprimedec(F, 3)[1])[1];
P = [1, 0, 2, 0, 0; 1, -1, 0, 0, 1; 1, 1, -1, 1, 0; 1, 1, -1, -1, 0; 1, -1, 0, 0, -1];
{
my(p = 11, Pp = idealprimedec(F, p));
if (#Pp != 1, error("11 is not inert"));
my(t0 = getabstime(), Tp = brandt(Pp[1])[1], D = P^(-1) * Tp * P);
print("p = ", p, "  N = ", p^4, "  row sums ", vector(h, i, sum(j = 1, h, Tp[i,j])), "  commute T3: ", Tp*T3 == T3*Tp,
      "  diag in T3-basis: ", vector(5, i, D[i,i]), "  offdiag zero: ", D == matdiagonal(vector(5, i, D[i,i])),
      "  (", (getabstime()-t0)\1000, " s)");
print("T11 = ", Tp);
print("agrees with data/s5-more.txt of AHM II: ", Tp == [2738, 2976, 2976, 2976, 2976; 2976, 2836, 2976, 2976, 2878; 2976, 2976, 2836, 2878, 2976; 2976, 2976, 2878, 2836, 2976; 2976, 2878, 2976, 2976, 2836]);
}
quit;
