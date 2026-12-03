/* MUT examples (Section 4): rational invariants of the codimension-one Tate datum of E x E, E supersingular over F_{p^2},
   B = B_{p,infinity} = (-1,-p) for p = 3 mod 4, W = <2> + (B, Tr(x ybar)) = <2,2,2,2p,2p>, and its companion
   W' = <2,-2,-2,-2p,-2p>; and the sum of four squares versus its negative.   gp -q ee_datum.gp */
hasse(d, p) = { my(e = 1); for(i = 1, #d, for(j = i+1, #d, e *= hilbert(d[i], d[j], p))); e; }
inv(d) = { my(S = [2]); for(i = 1, #d, S = setunion(S, Set(factor(abs(d[i]))[,1]~)));
  [#select(x -> x < 0, d), core(prod(i = 1, #d, d[i])), vector(#S, k, [S[k], hasse(d, S[k])])]; }
{
foreach([3, 7, 11], p,
  my(W = [2,2,2,2*p,2*p], Wc = [2,-2,-2,-2*p,-2*p]);
  print("p=", p, "  W  = ", W, "  negative index, disc, Hasse: ", inv(W));
  print("      W' = ", Wc, "  negative index, disc, Hasse: ", inv(Wc)));
print("four squares: ", inv([1,1,1,1]), "   negative: ", inv([-1,-1,-1,-1]));
print("E x E ordinary, K = Q(sqrt(-7)): W = <2,2,14>: ", inv([2,2,14]));
}
quit;
