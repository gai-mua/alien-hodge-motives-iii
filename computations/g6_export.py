"""Export the periodic Temperley-Lieb Gram matrices G_g(T), g = 2, 4, 6, 8, as PARI matrices (file g_matrices.gp).

  python -B "AHM III/theory/compute/g6_export.py"

Uses the AHM II tool tl_gram (read only): G_g(T)_{ab} = (-2)^{m0(a,b)} T^{mT(a,b)}.
"""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
SC2 = Path(__file__).resolve().parents[3] / "standard conjectures 2.0" / "tools"
sys.path.insert(0, str(SC2))
import tl_gram  # noqa: E402

out = []
for g in (2, 4, 6, 8):
    M = tl_gram.meanders(g)
    rows = []
    for a in M:
        row = []
        for b in M:
            m0, mT = tl_gram.loops(a, b, g)
            row.append(f"(-2)^{m0}*T^{mT}")
        rows.append(", ".join(row))
    out.append(f"G{g}(T) = [" + "; ".join(rows) + "];")
Path(__file__).with_name("g_matrices.gp").write_text("\n".join(out) + "\n", encoding="utf-8")
print("sizes:", [len(tl_gram.meanders(g)) for g in (2, 4, 6, 8)])
