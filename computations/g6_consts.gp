/* AHM III: the factors of the characteristic polynomial of G6(T): constant terms and their factorisation. Output g6_consts.out */
read("g_matrices.gp");
fa = factor(charpoly(G6('T), 'x));
for (k = 1, #fa~, my(f = fa[k,1], c = polcoef(f, 0, 'x)); print("degree ", poldegree(f, 'x), " mult ", fa[k,2], ": constant ", factor(c), " leading-constant sign ", sign(pollead(c, 'T)), "  trace coeff ", -polcoef(f, poldegree(f,'x)-1, 'x)));
print("trace G6 = ", trace(G6('T)));
quit;
