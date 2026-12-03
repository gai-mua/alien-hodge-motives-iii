/* MUT U0 (rho2): Hecke fields of the 4 cuspidal pi on the Theorem B fourfold.
   Run from "standard conjectures 2.0" (reads its Brandt library read-only; writes nothing there):
     bin/gp64.exe -q -s 4000000000 "../AHM III/theory/compute/s5_hecke_field.gp" */
read("gp/s5_brandt_lib.gp");
T3 = brandt(idealprimedec(F, 3)[1])[1];
P = [1, 0, 2, 0, 0; 1, -1, 0, 0, 1; 1, 1, -1, 1, 0; 1, 1, -1, -1, 0; 1, -1, 0, 0, -1];
print("T3 == stored: ", T3 == [10, 18, 18, 18, 18; 18, 6, 18, 18, 22; 18, 18, 6, 22, 18; 18, 18, 22, 6, 18; 18, 22, 18, 18, 6]);
L = concat(idealprimedec(F, 17), idealprimedec(F, 7));
L = select(Q -> Q != q1, L);
{
for (k = 1, #L,
  my(Q = L[k], t0 = getabstime(), Tq = brandt(Q)[1], D = P^(-1) * Tq * P);
  print("prime above ", Q.p, " (#", k, ", norm ", idealnorm(F, Q), "): commute T3 ", Tq*T3 == T3*Tq);
  print("   block ker(-8):  ", matrix(2, 2, i, j, D[1+i, 1+j]), "  charpoly ", charpoly(matrix(2, 2, i, j, D[1+i, 1+j])));
  print("   block ker(-16): ", matrix(2, 2, i, j, D[3+i, 3+j]), "  charpoly ", charpoly(matrix(2, 2, i, j, D[3+i, 3+j])));
  print("   (", (getabstime()-t0)\1000, " s)"));
}
quit;
