import Mathlib

/-!
# Ramanujan–Hodge: the linear-algebra core (SC 2.0, 2026-11-29)

* `gram_posDef` — the Gram principle: `U * Uᴴ` is positive definite for invertible `U`.
* `signGauge_posDef` — conjugation by an invertible self-adjoint matrix (e.g. a ±1 diagonal gauge) preserves
  positive definiteness.
* `gauge_congr`, `posDef_of_gauge` — the normalization lemma for Tian–Xiao Thm 4.3(3): a symmetric matrix
  `H a b = p a * d a * G a b / d b` (positive `p`, nonzero `d`, `G` symmetric with nonzero off-diagonal entries)
  is a positive multiple of a congruence of `G`.
* `G4`, `G4_posDef` — the periodic Temperley–Lieb Gram matrix for `g = 4` (six Goren–Oort cycles) is positive
  definite on the Ramanujan interval `-2 < T < 2`.
-/

open Matrix
open scoped ComplexOrder

namespace SC2.RamanujanHodge

section general

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Gram principle.** -/
theorem gram_posDef (U : Matrix n n ℂ) (hU : IsUnit U) : (U * Uᴴ).PosDef := by
  have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff (x := (1 : Matrix n n ℂ)) hU).2 PosDef.one
  simpa [Matrix.star_eq_conjTranspose] using h

/-- **Gauge invariance.** -/
theorem signGauge_posDef (E A : Matrix n n ℝ) (hE : IsUnit E) (hEs : star E = E) :
    (E * A * E).PosDef ↔ A.PosDef := by
  have h := Matrix.IsUnit.posDef_star_right_conjugate_iff (x := A) hE
  rwa [hEs] at h

/-- **Normalization (gauge) lemma.** -/
theorem gauge_congr (p d : n → ℝ) (_hp : ∀ a, 0 < p a) (hd : ∀ a, d a ≠ 0) (G H : Matrix n n ℝ)
    (hG : ∀ a b, G b a = G a b) (hoff : ∀ a b, a ≠ b → G a b ≠ 0) (hHs : ∀ a b, H b a = H a b)
    (hH : ∀ a b, H a b = p a * d a * G a b / d b) (a0 : n) :
    H = (p a0 * d a0 ^ 2) • (diagonal (fun a => (d a)⁻¹) * G * diagonal (fun a => (d a)⁻¹)) := by
  have hk : ∀ a b, p a * d a ^ 2 = p b * d b ^ 2 := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    · have h1 := hHs a b
      rw [hH, hH, hG] at h1
      have hg := hoff a b hab
      have hda := hd a
      have hdb := hd b
      field_simp at h1
      linarith
  ext a b
  rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, hH, hk a0 a]
  have hda := hd a
  have hdb := hd b
  field_simp

/-- **Corollary.** Under the hypotheses of `gauge_congr`, `G` positive definite implies `H` positive definite. -/
theorem posDef_of_gauge (p d : n → ℝ) (hp : ∀ a, 0 < p a) (hd : ∀ a, d a ≠ 0) (G H : Matrix n n ℝ)
    (hG : ∀ a b, G b a = G a b) (hoff : ∀ a b, a ≠ b → G a b ≠ 0) (hHs : ∀ a b, H b a = H a b)
    (hH : ∀ a b, H a b = p a * d a * G a b / d b) (a0 : n) (hGp : G.PosDef) : H.PosDef := by
  rw [gauge_congr p d hp hd G H hG hoff hHs hH a0]
  have hD : IsUnit (diagonal (fun a => (d a)⁻¹)) := by
    rw [Matrix.isUnit_diagonal]
    exact Pi.isUnit_iff.mpr fun a => isUnit_iff_ne_zero.mpr (inv_ne_zero (hd a))
  have hDs : star (diagonal (fun a => (d a)⁻¹)) = diagonal (fun a => (d a)⁻¹) := by
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose]
    rfl
  have hc := (signGauge_posDef _ G hD hDs).2 hGp
  have hk : 0 < p a0 * d a0 ^ 2 := by
    have := hd a0
    have := hp a0
    positivity
  exact hc.smul hk

end general

section g4

/-- The periodic Temperley–Lieb Gram matrix `(-2)^{m₀} T^{m_T}` for `g = 4`, `r = 2` (Tian–Xiao §3.2). The six
semi-meanders are listed in the order of `tools/tl_gram.py`. -/
def G4 (T : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![4, T, -2, T ^ 2, -2 * T, T;
     T, 4, -2 * T, T, -2, T ^ 2;
     -2, -2 * T, 4, -2, T, -2 * T;
     T ^ 2, T, -2, 4, -2 * T, T;
     -2 * T, -2, T, -2 * T, 4, -2;
     T, T ^ 2, -2 * T, T, -2, 4]

/-- The quadratic form of `G4` as a weighted sum of squares (LDLᵀ, `tools/tl_gram.py`). -/
theorem G4_quad (T : ℝ) (x : Fin 6 → ℝ) (h16 : T ^ 2 - 16 ≠ 0) (h2 : T ^ 2 + 2 ≠ 0) :
    x ⬝ᵥ (G4 T *ᵥ x) =
      4 * (x 0 + T / 4 * x 1 - 1 / 2 * x 2 + T ^ 2 / 4 * x 3 - T / 2 * x 4 + T / 4 * x 5) ^ 2
      + (16 - T ^ 2) / 4 * (x 1 + 6 * T / (T ^ 2 - 16) * x 2 + T * (T ^ 2 - 4) / (T ^ 2 - 16) * x 3
          - 2 * (T ^ 2 - 4) / (T ^ 2 - 16) * x 4 - 3 * T ^ 2 / (T ^ 2 - 16) * x 5) ^ 2
      + 12 * (4 - T ^ 2) / (16 - T ^ 2) * (x 2 + (T ^ 2 - 4) / 6 * x 3 - T / 4 * x 4 - T / 2 * x 5) ^ 2
      + (4 - T ^ 2) * (T ^ 2 + 2) / 3 * (x 3 - 3 * T / (2 * (T ^ 2 + 2)) * x 4) ^ 2
      + 3 * (4 - T ^ 2) / (2 * (T ^ 2 + 2)) * (x 4 - (T ^ 2 + 2) / 3 * x 5) ^ 2
      + (4 - T ^ 2) ^ 2 / 6 * x 5 ^ 2 := by
  have h16' : 16 - T ^ 2 ≠ 0 := fun h => h16 (by linarith)
  simp [G4, dotProduct, mulVec, Fin.sum_univ_six]
  field_simp
  ring

/-- **The Ramanujan–Hodge sign law for `g = 4`.** On the Ramanujan interval the Goren–Oort Gram matrix is
positive definite. -/
theorem G4_posDef (T : ℝ) (hT1 : -2 < T) (hT2 : T < 2) : (G4 T).PosDef := by
  have hT : T ^ 2 < 4 := by nlinarith
  have h16 : T ^ 2 - 16 ≠ 0 := by nlinarith
  have h2 : T ^ 2 + 2 ≠ 0 := by positivity
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [G4]
  · intro x hx
    rw [star_trivial, G4_quad T x h16 h2]
    have c1 : 0 < (16 - T ^ 2) / 4 := by apply div_pos <;> nlinarith
    have c2 : 0 < 12 * (4 - T ^ 2) / (16 - T ^ 2) := by apply div_pos <;> nlinarith
    have c3 : 0 < (4 - T ^ 2) * (T ^ 2 + 2) / 3 := by apply div_pos <;> nlinarith
    have c4 : 0 < 3 * (4 - T ^ 2) / (2 * (T ^ 2 + 2)) := by apply div_pos <;> nlinarith
    have c5 : 0 < (4 - T ^ 2) ^ 2 / 6 := by apply div_pos <;> nlinarith
    set y0 := x 0 + T / 4 * x 1 - 1 / 2 * x 2 + T ^ 2 / 4 * x 3 - T / 2 * x 4 + T / 4 * x 5 with hy0
    set y1 := x 1 + 6 * T / (T ^ 2 - 16) * x 2 + T * (T ^ 2 - 4) / (T ^ 2 - 16) * x 3
          - 2 * (T ^ 2 - 4) / (T ^ 2 - 16) * x 4 - 3 * T ^ 2 / (T ^ 2 - 16) * x 5 with hy1
    set y2 := x 2 + (T ^ 2 - 4) / 6 * x 3 - T / 4 * x 4 - T / 2 * x 5 with hy2
    set y3 := x 3 - 3 * T / (2 * (T ^ 2 + 2)) * x 4 with hy3
    set y4 := x 4 - (T ^ 2 + 2) / 3 * x 5 with hy4
    by_contra hle
    push Not at hle
    have q0 := sq_nonneg y0
    have q1 := mul_nonneg c1.le (sq_nonneg y1)
    have q2 := mul_nonneg c2.le (sq_nonneg y2)
    have q3 := mul_nonneg c3.le (sq_nonneg y3)
    have q4 := mul_nonneg c4.le (sq_nonneg y4)
    have q5 := mul_nonneg c5.le (sq_nonneg (x 5))
    have z : ∀ c y : ℝ, 0 < c → c * y ^ 2 = 0 → y = 0 := by
      intro c y hc h
      rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact pow_eq_zero_iff two_ne_zero |>.mp h
    have e5 : x 5 = 0 := z _ _ c5 (by linarith)
    have e4' : y4 = 0 := z _ _ c4 (by linarith)
    have e3' : y3 = 0 := z _ _ c3 (by linarith)
    have e2' : y2 = 0 := z _ _ c2 (by linarith)
    have e1' : y1 = 0 := z _ _ c1 (by linarith)
    have e0' : y0 = 0 := z 4 _ (by norm_num) (by linarith)
    have e4 : x 4 = 0 := by rw [hy4, e5] at e4'; linarith
    have e3 : x 3 = 0 := by rw [hy3, e4] at e3'; linarith
    have e2 : x 2 = 0 := by rw [hy2, e3, e4, e5] at e2'; linarith
    have e1 : x 1 = 0 := by rw [hy1, e2, e3, e4, e5] at e1'; linarith
    have e0 : x 0 = 0 := by rw [hy0, e1, e2, e3, e4, e5] at e0'; linarith
    apply hx
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]

end g4

section unitary3

/-! ### The unitary fourfold `Sh_{1,2}` (Helm–Tian–Xiao Thm 6.8, `n = 3`)

With normalized Satake parameters `a, b, c` on the unit circle (`star a = a⁻¹`, tempered), the π-part of the
intersection matrix of the supersingular cycles `Y₁, Y₂, Y₃` is (HTX Thm 6.8 divided by `s₃`)
`H = !![3, -2 s₁, s₂; -2 s̄₁, |s₁|² + 3, -2 s₁; s̄₂, -2 s̄₁, 3]`. It is the Gram matrix `U * Uᴴ` of the Lagrange
basis: column `k` of `U` is the coefficient vector of `∏_{j ≠ k} (x - γ_j)`. -/

/-- The Lagrange coefficient matrix. -/
def U3 (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![b * c, a * c, a * b; -(b + c), -(a + c), -(a + b); 1, 1, 1]

/-- The normalized HTX intersection matrix for `n = 3` on the unit circle. -/
def H3 (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![3, -2 * (a + b + c), a * b + b * c + c * a;
     -2 * star (a + b + c), star (a + b + c) * (a + b + c) + 3, -2 * (a + b + c);
     star (a * b + b * c + c * a), -2 * star (a + b + c), 3]

theorem U3_det (a b c : ℂ) : (U3 a b c).det = -((a - b) * (b - c) * (c - a)) := by
  simp [U3, Matrix.det_fin_three]
  ring

/-- **Gram realization** of the HTX matrix. -/
theorem H3_eq_gram (a b c : ℂ) (ha : star a = a⁻¹) (hb : star b = b⁻¹) (hc : star c = c⁻¹)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) : H3 a b c = U3 a b c * (U3 a b c)ᴴ := by
  have ha' : (starRingEnd ℂ) a = a⁻¹ := ha
  have hb' : (starRingEnd ℂ) b = b⁻¹ := hb
  have hc' : (starRingEnd ℂ) c = c⁻¹ := hc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H3, U3, Matrix.mul_apply, Fin.sum_univ_three, ha', hb', hc'] <;>
    field_simp <;> ring

/-- **Ramanujan–Hodge for the unitary fourfold.** Tempered (unit-circle) and regular (distinct) Satake parameters
give a positive definite intersection form on the π-part of the supersingular cycles. -/
theorem H3_posDef (a b c : ℂ) (ha : star a = a⁻¹) (hb : star b = b⁻¹) (hc : star c = c⁻¹)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (H3 a b c).PosDef := by
  rw [H3_eq_gram a b c ha hb hc ha0 hb0 hc0]
  apply gram_posDef
  rw [Matrix.isUnit_iff_isUnit_det, U3_det]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc)) (sub_ne_zero.mpr hca)))

end unitary3

section lagrange

/-! ### 2B, unitary family, all `n`: the Lagrange Gram matrix

Column `k` of `lagU γ` is the coefficient vector of the nodal polynomial `∏_{j ≠ k} (X − γ_j)`. By R9 the HTX
intersection matrix on a regular tempered π-part is `lagU γ * (lagU γ)ᴴ` (up to a positive scalar); here we prove
that this Gram matrix is positive definite for every `n` and every injective `γ`. -/

open Polynomial

variable {n : ℕ}

/-- The Lagrange coefficient matrix. -/
noncomputable def lagU (γ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => (Lagrange.nodal (Finset.univ.erase k) γ).coeff i

/-- `vandermonde γ * lagU γ` is diagonal: entry `(i, k)` is the nodal polynomial `P_k` evaluated at `γ i`. -/
theorem vandermonde_mul_lagU (γ : Fin n → ℂ) (i k : Fin n) :
    (Matrix.vandermonde γ * lagU γ) i k = (Lagrange.nodal (Finset.univ.erase k) γ).eval (γ i) := by
  have hdeg : (Lagrange.nodal (Finset.univ.erase k) γ).natDegree < n := by
    rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
    exact Nat.sub_lt (Fin.pos k) one_pos
  rw [eval_eq_sum_range' hdeg, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.vandermonde_apply, lagU, mul_comm]

theorem lagU_isUnit (γ : Fin n → ℂ) (hγ : Function.Injective γ) : IsUnit (lagU γ) := by
  have hW : IsUnit (Matrix.vandermonde γ) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hγ)
  have hD : Matrix.vandermonde γ * lagU γ =
      Matrix.diagonal (fun k => (Lagrange.nodal (Finset.univ.erase k) γ).eval (γ k)) := by
    ext i k
    rw [vandermonde_mul_lagU, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h]
    · exact Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
  have hDu : IsUnit (Matrix.diagonal (fun k => (Lagrange.nodal (Finset.univ.erase k) γ).eval (γ k))) := by
    rw [Matrix.isUnit_diagonal]
    refine Pi.isUnit_iff.mpr fun k => isUnit_iff_ne_zero.mpr ?_
    refine Lagrange.eval_nodal_not_at_node fun j hj => ?_
    exact fun h => (Finset.mem_erase.mp hj).1 (hγ h).symm
  rw [← hD] at hDu
  exact (isUnit_of_mul_isUnit_right hDu)

/-- **Ramanujan–Hodge for the unitary family, all `n`** (linear-algebra core): the Lagrange Gram matrix of
pairwise distinct Satake parameters is positive definite. -/
theorem lagrange_gram_posDef (γ : Fin n → ℂ) (hγ : Function.Injective γ) :
    (lagU γ * (lagU γ)ᴴ).PosDef :=
  gram_posDef _ (lagU_isUnit γ hγ)

end lagrange

section s5

/-- **S5 assembly.** The two cuspidal Tian–Xiao parameters of the fourfold `X/F̄₃` (`T = a₃/9` with
`a₃ ∈ {−8, −16}`, `S5Certificate.lean`) give positive definite Goren–Oort Gram matrices. -/
theorem s5_cusp_posDef : (G4 (-8 / 9)).PosDef ∧ (G4 (-16 / 9)).PosDef :=
  ⟨G4_posDef _ (by norm_num) (by norm_num), G4_posDef _ (by norm_num) (by norm_num)⟩

/-- **S5 at `p = 5`** (`N𝔭 = 625`, `T = a₅/25` with `a₅ ∈ {6, −38}`). -/
theorem s5_cusp_posDef_p5 : (G4 (6 / 25)).PosDef ∧ (G4 (-38 / 25)).PosDef :=
  ⟨G4_posDef _ (by norm_num) (by norm_num), G4_posDef _ (by norm_num) (by norm_num)⟩

end s5

section generalA

/-! ### Theorem A for every even `g` (quaternionic family): from the spin-chain Gram identity

`SpinCert.lean` certifies in the kernel (g = 4, 6, 8) and `tools/spin_exact.py` verifies exactly (g ≤ 14) the identity
`(−1)^{g/2} G(2 cos φ) = V V*`; `SC2-RESULTS.md` R12 proves it for all `g`. Tian–Xiao Thm 3.5 gives
`det G = ±(T² − 4)^t`. The implication below is the remaining (linear-algebra) step. -/

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]

/-- **Gram + nonvanishing determinant ⇒ positive definite.** -/
theorem posDef_of_gram_det (G : Matrix m m ℂ) (V : Matrix m k ℂ) (hG : G = V * Vᴴ) (hdet : G.det ≠ 0) :
    G.PosDef := by
  have hps : G.PosSemidef := hG ▸ posSemidef_self_mul_conjTranspose V
  exact (hps.posDef_iff_det_ne_zero).2 hdet

end generalA

section theoremC

/-! ### Theorem C (conditional): the sign lemma

On a weight-`(k, w)` Asai summand with `g = 2`, the base part of the intersection matrix is the Tian–Xiao `g = 2`
matrix `G2 T = [[−2, T], [T, −2]]` (negative definite for `|T| < 2`, the Hodge index sign on the Hilbert modular
surface), and the coefficient part is the fibrewise intersection form on primitive algebraic divisor classes of the
supersingular fibres (negative definite by the Hodge index theorem). Their Kronecker product is positive definite,
which is the sign the Hodge standard conjecture predicts in codimension 2. -/

open scoped Kronecker

def G2 (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-2, T; T, -2]

theorem neg_G2_posDef (T : ℝ) (h1 : -2 < T) (h2 : T < 2) : (-G2 T).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [G2]
  · intro x hx
    rw [star_trivial]
    simp [G2, dotProduct, mulVec, Fin.sum_univ_two]
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; funext i; fin_cases i <;> simp [h.1, h.2]
    have e : x 0 * (-(T * x 1) + 2 * x 0) + x 1 * (2 * x 1 + -(T * x 0))
        = (2 - T) / 2 * (x 0 + x 1) ^ 2 + (2 + T) / 2 * (x 0 - x 1) ^ 2 := by ring
    rw [e]
    have ha : 0 < (2 - T) / 2 := by linarith
    have hb : 0 < (2 + T) / 2 := by linarith
    by_cases h : x 0 + x 1 = 0
    · have h' : x 0 - x 1 ≠ 0 := by
        intro h''
        rcases hx' with h0 | h0
        · exact h0 (by linarith)
        · exact h0 (by linarith)
      have := mul_pos hb (pow_pos (abs_pos.mpr h') 2)
      rw [sq_abs] at this
      nlinarith [mul_nonneg ha.le (sq_nonneg (x 0 + x 1))]
    · have := mul_pos ha (pow_pos (abs_pos.mpr h) 2)
      rw [sq_abs] at this
      nlinarith [mul_nonneg hb.le (sq_nonneg (x 0 - x 1))]

/-- **Kronecker of two negative definite matrices is positive definite.** -/
theorem kron_negDef_posDef {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix n₁ n₁ ℝ) (B : Matrix n₂ n₂ ℝ) (hA : (-A).PosDef) (hB : (-B).PosDef) : (A ⊗ₖ B).PosDef := by
  have h := hA.kronecker hB
  have e : (-A) ⊗ₖ (-B) = A ⊗ₖ B := by
    ext ⟨i, i'⟩ ⟨j, j'⟩; simp [Matrix.kroneckerMap_apply]
  rwa [e] at h

/-- **Theorem C, sign step.** -/
theorem theoremC_sign (T : ℝ) (h1 : -2 < T) (h2 : T < 2) {n₂ : Type*} [Fintype n₂] [DecidableEq n₂]
    (C : Matrix n₂ n₂ ℝ) (hC : (-C).PosDef) : (G2 T ⊗ₖ C).PosDef :=
  kron_negDef_posDef _ _ (neg_G2_posDef T h1 h2) hC

end theoremC

end SC2.RamanujanHodge

#print axioms SC2.RamanujanHodge.s5_cusp_posDef_p5
#print axioms SC2.RamanujanHodge.posDef_of_gram_det
#print axioms SC2.RamanujanHodge.theoremC_sign

#print axioms SC2.RamanujanHodge.lagrange_gram_posDef
#print axioms SC2.RamanujanHodge.s5_cusp_posDef
#print axioms SC2.RamanujanHodge.H3_posDef
#print axioms SC2.RamanujanHodge.G4_posDef
#print axioms SC2.RamanujanHodge.posDef_of_gauge
#print axioms SC2.RamanujanHodge.gram_posDef

#print axioms SC2.RamanujanHodge.signGauge_posDef
#print axioms SC2.RamanujanHodge.gauge_congr
#print axioms SC2.RamanujanHodge.G4_quad
#print axioms SC2.RamanujanHodge.U3_det
#print axioms SC2.RamanujanHodge.H3_eq_gram
#print axioms SC2.RamanujanHodge.vandermonde_mul_lagU
#print axioms SC2.RamanujanHodge.lagU_isUnit
#print axioms SC2.RamanujanHodge.neg_G2_posDef
#print axioms SC2.RamanujanHodge.kron_negDef_posDef
