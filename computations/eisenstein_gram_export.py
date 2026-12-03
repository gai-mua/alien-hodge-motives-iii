"""Export the exact Goren-Oort Gram (-1)^{g/2} G_g(T) at T = (N+1)/q (N = q^2) as PARI matrices (MUT R-3)."""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "standard conjectures 2.0" / "tools"))
import tl_gram  # noqa: E402

out = []
for g in (2, 4, 6, 8):
    M = tl_gram.meanders(g)
    for q in (3, 5, 7, 9, 25):
        rows = []
        for a in M:
            row = []
            for b in M:
                m0, mT = tl_gram.loops(a, b, g)
                row.append(f"(-1)^{g // 2}*(-2)^{m0}*((({q}^2+1)/{q}))^{mT}")
            rows.append(", ".join(row))
        out.append(f"EG[{g},{q}] = [" + "; ".join(rows) + "];")
Path(__file__).with_name("eisenstein_grams.gp").write_text(
    "EG = Map();\n" + "\n".join(s.replace(f"EG[", "mapput(EG, [").replace("] = ", "], ").rstrip(";") + ");" for s in out) + "\n",
    encoding="utf-8")
print("written", len(out))
