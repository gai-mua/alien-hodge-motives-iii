/-!
# SC 2.0, Theorem A (quaternionic family): kernel certificate of the spin-chain Gram identity

Core Lean only (no imports), checked by `decide` in the kernel.

For periodic semi-meanders `a, b` with `g` nodes and `g/2` arcs (Tian–Xiao §3.1; a meander is the list of signed arc
spans), let `v_a` be the twisted singlet link state in `(ℂ²)^{⊗g}`: each arc `i → j` carries `|↑_i ↓_j⟩ − |↓_i ↑_j⟩`,
and an arc crossing the seam is twisted by `z^{±1}` (`z = e^{iφ}`). As a Laurent polynomial in `z` (with `z̄ = z⁻¹`),

  `⟨v_a, v_b⟩ = (−1)^{g/2} · (−2)^{m₀(a,b)} · (z + z⁻¹)^{m_T(a,b)}`,

where `m₀` and `m_T` are the numbers of contractible and non-contractible loops of the diagram `D(a, b)`. That is,
`(−1)^{g/2} G(2 cos φ) = V V*` for the Tian–Xiao Gram matrix `G`. `checkG g ms = true` verifies every pair and every
coefficient. The same identity is verified exactly in `tools/spin_exact.py` for all `g ≤ 14`.
-/

namespace SC2.SpinCert

def get (a : List Int) (i : Nat) : Int := a.getD i 0

def modg (x : Int) (g : Nat) : Nat := (x % (g : Int)).toNat

/-- Walk one loop of `D(a, b)` from `x₀`: alternately follow an arc of `a` and an arc of `b` (on the universal cover). -/
def walk (a b : List Int) (g : Nat) (x0 : Int) : Nat → Int → List Nat → Int × List Nat
  | 0, x, vis => (x, vis)
  | fuel + 1, x, vis =>
    let i := modg x g
    let x1 := x + get a i
    let j := modg x1 g
    let x2 := x1 + get b j
    let vis' := j :: i :: vis
    if modg x2 g == modg x0 g then (x2, vis') else walk a b g x0 fuel x2 vis'

/-- `(m₀, m_T)`: a loop is contractible iff the walk closes on the cylinder without winding. -/
def loopsAux (a b : List Int) (g : Nat) : Nat → List Nat → Nat × Nat → Nat × Nat
  | 0, _, acc => acc
  | k + 1, seen, (m0, mT) =>
    let x0 := g - (k + 1)
    if seen.contains x0 then loopsAux a b g k seen (m0, mT)
    else
      let r := walk a b g (x0 : Int) g (x0 : Int) []
      let acc := if r.1 == (x0 : Int) then (m0 + 1, mT) else (m0, mT + 1)
      loopsAux a b g k (r.2 ++ seen) acc

def arcsOf (a : List Int) (g : Nat) : List (Nat × Nat × Bool) :=
  (List.range g).filterMap fun i =>
    let s := get a i
    if s > 0 then some (i, modg ((i : Int) + s) g, decide ((g : Int) ≤ (i : Int) + s)) else none

/-- The link state: list of `(spin configuration as bit mask, exponent of z, sign)`. -/
def expand : List (Nat × Nat × Bool) → List (Nat × Int × Int)
  | [] => [(0, 0, 1)]
  | (i, j, seam) :: rest =>
    (expand rest).flatMap fun t =>
      [(t.1 + 2 ^ j, t.2.1 + (if seam then 1 else 0), t.2.2),
       (t.1 + 2 ^ i, t.2.1 - (if seam then 1 else 0), -t.2.2)]

/-- Coefficient of `z^d` in `⟨v_a, v_b⟩ = Σ conj(c_a) c_b` (with `conj z = z⁻¹`). -/
def coef (va vb : List (Nat × Int × Int)) (d : Int) : Int :=
  va.foldl (fun acc ta => vb.foldl (fun acc2 tb =>
    if ta.1 == tb.1 && tb.2.1 - ta.2.1 == d then acc2 + ta.2.2 * tb.2.2 else acc2) acc) 0

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def ipow (b : Int) : Nat → Int
  | 0 => 1
  | n + 1 => b * ipow b n

/-- Coefficient of `z^d` in `(−1)^{g/2} (−2)^{m₀} (z + z⁻¹)^{m_T}`. -/
def tc (m0 mT g : Nat) (d : Int) : Int :=
  let s := ipow (-1) (g / 2) * ipow (-2) m0
  if d.natAbs ≤ mT && (((mT : Int) - d) % 2 == 0) then s * (binom mT ((((mT : Int) - d) / 2).toNat) : Int) else 0

def checkPair (g : Nat) (a b : List Int) : Bool :=
  let r := loopsAux a b g g [] (0, 0)
  let va := expand (arcsOf a g)
  let vb := expand (arcsOf b g)
  (List.range (2 * g + 1)).all fun t => coef va vb ((t : Int) - g) == tc r.1 r.2 g ((t : Int) - g)

def checkG (g : Nat) (ms : List (List Int)) : Bool :=
  ms.all fun a => ms.all fun b => checkPair g a b

def mean4 : List (List Int) := [[-3, 3, 1, -1], [-1, -3, 3, 1], [-1, 1, -1, 1], [1, -1, -3, 3], [1, -1, 1, -1],
  [3, 1, -1, -3]]

def mean6 : List (List Int) := [[-5, 5, 1, -1, 1, -1], [-5, 5, 3, 1, -1, -3], [-3, -5, 5, 3, 1, -1],
  [-3, 1, -1, 3, 1, -1], [-1, -5, 5, 1, -1, 1], [-1, -3, -5, 5, 3, 1], [-1, -3, 1, -1, 3, 1], [-1, 1, -1, -5, 5, 1],
  [-1, 1, -1, 1, -1, 1], [-1, 3, 1, -1, -3, 1], [1, -1, -5, 5, 1, -1], [1, -1, -3, -5, 5, 3], [1, -1, -3, 1, -1, 3],
  [1, -1, 1, -1, -5, 5], [1, -1, 1, -1, 1, -1], [1, -1, 3, 1, -1, -3], [3, 1, -1, -3, -5, 5], [3, 1, -1, -3, 1, -1],
  [5, 1, -1, 1, -1, -5], [5, 3, 1, -1, -3, -5]]

/-- Sanity: the diagonal of `G` (g = 4): `D(a, a)` has `m₀ = 2`, `m_T = 0`. -/
theorem diag4 : loopsAux [-3, 3, 1, -1] [-3, 3, 1, -1] 4 4 [] (0, 0) = (2, 0) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **Kernel certificate, g = 4** (6 semi-meanders, 36 pairs). -/
theorem spin_gram_g4 : checkG 4 mean4 = true := by decide +kernel

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- **Kernel certificate, g = 6** (20 semi-meanders, 400 pairs). -/
theorem spin_gram_g6 : checkG 6 mean6 = true := by decide +kernel

end SC2.SpinCert

#print axioms SC2.SpinCert.spin_gram_g4
#print axioms SC2.SpinCert.spin_gram_g6

#print axioms SC2.SpinCert.diag4
