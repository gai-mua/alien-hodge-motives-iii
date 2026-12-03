import Mathlib

set_option linter.unusedSectionVars false

/-!
# MUT kernel: the linear-algebra and finite-combinatorial skeleton of Motivic Unification Theory

Every statement here is the exact finite core of a structural theorem of MUT (`MUT-THEORY-v1.md`). The geometric
inputs (Honda–Tate, Kottwitz, Tate's theorem, Milne's reduction, the basic-locus cycles of AHM II) are not modelled;
the theorems below show that, once those inputs are granted, everything else is forced.

* §1 **Hasse barrier** (Layer I = Kottwitz image). A real nondegenerate form of rank `n` with `s` negative directions
  is seen by the finite places only through `finInv s = ((−1)^s, (−1)^{s(s−1)/2})`, i.e. through `s mod 4`.
  `hasse_barrier`: positive definiteness is detectable from finite data iff `n ≤ 3`; for hermitian (CM-type)
  blocks only `s mod 2` is seen and `hermitian_barrier` puts the wall at rank 2. §1b proves the Hasse–Witt formula
  `ε_∞ = (−1)^{s(s−1)/2}` for real diagonal forms (`hasseInf_eq`, `shadow_eq_finInv`) and the barrier for actual
  forms (`hasse_barrier_forms`).
* §2 **Polarization calculus** (𝕄 is a polarized tensor universe): positive definiteness is stable under
  `⊕`, `⊗`, duals, sub-objects and positive Tate twists.
* §3 **Bridge theorem** (positivity ⇐ existence) and the **dissolution equivalence**: a form is positive definite
  iff it admits an admissible bridge into a polarized object; with known targets, positivity is automatic.
* §4 **Kottwitz–Rosati criterion**: for a nondegenerate symmetric form `S` with `ψ(1,1) > 0`,
  `S` is positive definite iff the Rosati trace form `F ↦ tr(F S⁻¹ Fᵀ S)` on `End` is positive definite.
  This is the finite core of "HSC ⇔ the motivic automorphism group is compact at ∞".
* §5 **Unified Cartan principle**: `Uᵀ C U` with `C` a symmetric involution is positive definite iff `C = 1`
  (generalizes AHM II `deficit_posDef_iff` from permutation involutions to every Weil-operator involution).
-/

open Matrix
open scoped Kronecker

namespace MUT.Kernel

/-! ## §1 The Hasse barrier -/

/-- The finite-place shadow of the signature: discriminant sign and Hasse–Witt invariant at `∞`. -/
def finInv (s : ℕ) : ZMod 2 × ZMod 2 := ((s : ZMod 2), (Nat.choose s 2 : ZMod 2))

theorem choose_two_add_four (s : ℕ) : Nat.choose (s + 4) 2 = Nat.choose s 2 + (4 * s + 6) := by
  have h1 : Nat.choose (s + 1) 2 = Nat.choose s 2 + s := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have h2 : Nat.choose (s + 2) 2 = Nat.choose (s + 1) 2 + (s + 1) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have h3 : Nat.choose (s + 3) 2 = Nat.choose (s + 2) 2 + (s + 2) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have h4 : Nat.choose (s + 4) 2 = Nat.choose (s + 3) 2 + (s + 3) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
  omega

/-- The finite shadow is 4-periodic. -/
theorem finInv_add_four (s : ℕ) : finInv (s + 4) = finInv s := by
  unfold finInv
  rw [choose_two_add_four]
  ext
  · push_cast
    have : (4 : ZMod 2) = 0 := by decide
    rw [this, add_zero]
  · push_cast
    have h4 : (4 : ZMod 2) = 0 := by decide
    have h6 : (6 : ZMod 2) = 0 := by decide
    rw [h4, h6]; ring

theorem finInv_mod_four (s : ℕ) : finInv s = finInv (s % 4) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases h : s < 4
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨t, rfl⟩ : ∃ t, s = t + 4 := ⟨s - 4, by omega⟩
      rw [finInv_add_four, ih t (by omega)]
      congr 1; omega

/-- **The shadow is exactly `s mod 4`.** -/
theorem finInv_eq_iff (s t : ℕ) : finInv s = finInv t ↔ s % 4 = t % 4 := by
  rw [finInv_mod_four s, finInv_mod_four t]
  have hs : s % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have ht : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize s % 4 = a at hs ⊢
  generalize t % 4 = b at ht ⊢
  interval_cases a <;> interval_cases b <;> decide

/-- **Rank ≤ 3 is decidable from finite data** (AHM I, `decide_le3`). -/
theorem decide_le3 {s t : ℕ} (hs : s ≤ 3) (ht : t ≤ 3) (h : finInv s = finInv t) : s = t := by
  rw [finInv_eq_iff] at h; omega

/-- **Rank 4 is blind** (AHM I, `blind_rank4`): positive definite and negative definite look the same. -/
theorem blind_rank4 : finInv 0 = finInv 4 := by decide

/-- **Hasse barrier.** Positive definiteness of a rank-`n` form is determined by the finite-place shadow iff `n < 4`. -/
theorem hasse_barrier (n : ℕ) : (∀ t ≤ n, finInv t = finInv 0 → t = 0) ↔ n < 4 := by
  constructor
  · intro h
    by_contra hn
    have := h 4 (by omega) blind_rank4.symm
    omega
  · intro hn t ht h
    exact decide_le3 (by omega) (by norm_num) h

/-- **Size of the blind set**: in rank `n ≥ 4` there are at least two signatures with the shadow of `0`. -/
theorem blind_set_nontrivial (n : ℕ) (hn : 4 ≤ n) : ∃ t, t ≤ n ∧ t ≠ 0 ∧ finInv t = finInv 0 :=
  ⟨4, hn, by norm_num, blind_rank4.symm⟩

/-- The finite shadow of a hermitian (CM-type) block: only the discriminant sign `(−1)^s` (Landherr). -/
def finInvU (s : ℕ) : ZMod 2 := (s : ZMod 2)

theorem finInvU_eq_iff (s t : ℕ) : finInvU s = finInvU t ↔ s % 2 = t % 2 := by
  unfold finInvU
  rw [ZMod.natCast_eq_natCast_iff']

/-- **Hermitian barrier.** For unitary blocks the finite places see only `s mod 2`: positive definiteness is
detectable from finite data iff the rank is `≤ 1`. (Orthogonal blocks: barrier at rank 4; unitary: rank 2.) -/
theorem hermitian_barrier (n : ℕ) : (∀ t ≤ n, finInvU t = finInvU 0 → t = 0) ↔ n < 2 := by
  constructor
  · intro h
    by_contra hn
    have := h 2 (by omega) ((finInvU_eq_iff 2 0).mpr (by norm_num))
    omega
  · intro hn t ht h
    rw [finInvU_eq_iff] at h
    omega

/-! ### §1b The Hasse–Witt formula at `∞` and the barrier for real forms -/

section hasseWitt

open Finset

variable {n : ℕ}

/-- Hilbert symbol at `∞` (additively in `ZMod 2`): `(a, b)_∞ = −1` iff `a < 0` and `b < 0`. -/
noncomputable def hilbInf (a b : ℝ) : ZMod 2 := if a < 0 ∧ b < 0 then 1 else 0


/-- Hasse–Witt invariant at `∞` of `⟨a₁, …, aₙ⟩`: `∏_{i<j} (aᵢ, aⱼ)_∞`, indexed by 2-subsets (`hasseInf_pair`). -/
noncomputable def hasseInf (a : Fin n → ℝ) : ZMod 2 :=
  ∑ t ∈ (univ : Finset (Fin n)).powersetCard 2, if ∀ i ∈ t, a i < 0 then 1 else 0

/-- Number of negative entries (negative inertia index). -/
noncomputable def negCount (a : Fin n → ℝ) : ℕ := (univ.filter fun i => a i < 0).card

/-- Sign of the discriminant, `(−1)^s`. -/
noncomputable def discSign (a : Fin n → ℝ) : ZMod 2 := (negCount a : ZMod 2)

theorem hasseInf_pair (a : Fin n → ℝ) (i j : Fin n) :
    (if ∀ k ∈ ({i, j} : Finset (Fin n)), a k < 0 then (1 : ZMod 2) else 0) = hilbInf (a i) (a j) := by
  unfold hilbInf
  simp [Finset.mem_insert, Finset.mem_singleton]

/-- **Hasse–Witt at `∞`**: `ε_∞ = (−1)^{s(s−1)/2}`. -/
theorem hasseInf_eq (a : Fin n → ℝ) : hasseInf a = (Nat.choose (negCount a) 2 : ZMod 2) := by
  classical
  unfold hasseInf negCount
  rw [Finset.sum_boole]
  congr 1
  rw [← Finset.card_powersetCard]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨h2, hneg⟩
    refine ⟨fun i hi => ?_, h2⟩
    simp [hneg i hi]
  · rintro ⟨hsub, h2⟩
    exact ⟨h2, fun i hi => by simpa using hsub hi⟩

/-- **The finite shadow of a real diagonal form is `finInv` of its number of negative entries.** -/
theorem shadow_eq_finInv (a : Fin n → ℝ) : (discSign a, hasseInf a) = finInv (negCount a) := by
  rw [hasseInf_eq]; rfl

theorem not_posDef_of_neg (a : Fin n → ℝ) (i : Fin n) (hi : a i < 0) : ¬ (diagonal a).PosDef := by
  intro h
  have := h.dotProduct_mulVec_pos (x := Pi.single i 1) (by simp)
  have e : star (Pi.single i (1 : ℝ)) ⬝ᵥ (diagonal a *ᵥ Pi.single i 1) = a i := by
    simp only [star_trivial, dotProduct, mulVec_diagonal]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [e] at this
  linarith

theorem posDef_of_pos (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) : (diagonal a).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_diagonal _) fun x hx => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simp only [star_trivial, dotProduct, mulVec_diagonal]
  have hterm : ∀ j, 0 ≤ x j * (a j * x j) := fun j => by nlinarith [ha j, sq_nonneg (x j)]
  have hpos : 0 < x i * (a i * x i) := by
    have : 0 < x i ^ 2 := by
      have h' : x i ≠ 0 := hi
      positivity
    have e : x i * (a i * x i) = a i * x i ^ 2 := by ring
    rw [e]; exact mul_pos (ha i) this
  calc 0 < x i * (a i * x i) := hpos
    _ ≤ ∑ j, x j * (a j * x j) := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)

/-- **Hasse barrier for real forms.** In every rank `n ≥ 4` there are two nondegenerate real diagonal forms with the
same discriminant sign and the same Hasse–Witt invariant at `∞` (hence, by Hasse–Minkowski existence, rational
forms with identical invariants at every finite place), one positive definite and one not. -/
theorem hasse_barrier_forms (hn : 4 ≤ n) : ∃ a b : Fin n → ℝ, (∀ i, a i ≠ 0) ∧ (∀ i, b i ≠ 0) ∧
    discSign a = discSign b ∧ hasseInf a = hasseInf b ∧ (diagonal a).PosDef ∧ ¬ (diagonal b).PosDef := by
  classical
  let b : Fin n → ℝ := fun i => if (i : ℕ) < 4 then -1 else 1
  have ha0 : negCount (fun _ : Fin n => (1 : ℝ)) = 0 := by simp [negCount]
  have hb4 : negCount b = 4 := by
    unfold negCount
    have : (univ.filter fun i : Fin n => b i < 0) = univ.filter fun i : Fin n => (i : ℕ) < 4 := by
      ext i
      simp only [b, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · simp [h]
      · constructor
        · intro h'; linarith
        · intro h'; exact absurd h' h
    rw [this, Fin.card_filter_val_lt]; omega
  have hs := shadow_eq_finInv (fun _ : Fin n => (1 : ℝ))
  have ht := shadow_eq_finInv b
  rw [ha0] at hs; rw [hb4] at ht
  have heq : (discSign (fun _ : Fin n => (1 : ℝ)), hasseInf (fun _ : Fin n => (1 : ℝ))) = (discSign b, hasseInf b) := by
    rw [hs, ht, blind_rank4]
  refine ⟨fun _ => 1, b, fun _ => one_ne_zero, fun i => ?_, (Prod.ext_iff.mp heq).1, (Prod.ext_iff.mp heq).2,
    posDef_of_pos _ fun _ => one_pos, not_posDef_of_neg b ⟨0, by omega⟩ (by simp [b])⟩
  simp only [b]; split_ifs <;> norm_num

end hasseWitt

/-! ## §2 Polarization calculus -/

section calculus

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `⊕`: orthogonal sum of polarized objects. -/
theorem pol_sum (A : Matrix m m ℝ) (B : Matrix n n ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    (fromBlocks A 0 0 B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [IsHermitian, fromBlocks_conjTranspose, hA.1.eq, hB.1.eq]; simp
  · intro x hx
    rw [star_trivial]
    have hsplit : x ⬝ᵥ (fromBlocks A 0 0 B *ᵥ x) =
        (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
      have hx' : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
        funext i; cases i <;> rfl
      conv_lhs => rw [hx']
      rw [fromBlocks_mulVec, dotProduct]
      simp [Fintype.sum_sum_type, dotProduct, zero_mulVec, mulVec]
    rw [hsplit]
    by_cases h1 : x ∘ Sum.inl = 0
    · have h2 : x ∘ Sum.inr ≠ 0 := by
        intro h2; apply hx; funext i
        cases i with
        | inl a => exact congrFun h1 a
        | inr b => exact congrFun h2 b
      have := hB.dotProduct_mulVec_pos h2
      rw [star_trivial] at this
      rw [h1]; simpa using this
    · have := hA.dotProduct_mulVec_pos h1
      rw [star_trivial] at this
      have hb := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
      rw [star_trivial] at hb
      linarith

/-- `⊗`: tensor product of polarized objects. -/
theorem pol_tensor (A : Matrix m m ℝ) (B : Matrix n n ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef :=
  hA.kronecker hB

/-- Duals: the dual polarization. -/
theorem pol_dual (A : Matrix n n ℝ) (hA : A.PosDef) : A⁻¹.PosDef :=
  hA.inv

/-- Sub-objects (and pull-back along any injective morphism). -/
theorem pol_sub (A : Matrix n n ℝ) (Γ : Matrix n m ℝ) (hA : A.PosDef) (hΓ : Function.Injective Γ.mulVec) :
    (Γᴴ * A * Γ).PosDef :=
  hA.conjTranspose_mul_mul_same hΓ

/-- Positive Tate twists (rescaling by a positive constant). -/
theorem pol_twist (A : Matrix n n ℝ) (hA : A.PosDef) {c : ℝ} (hc : 0 < c) : (c • A).PosDef :=
  hA.smul hc

end calculus

/-! ## §3 Bridge theorem and dissolution equivalence -/

section bridge

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **Bridge theorem (positivity ⇐ existence).** If the geometric form `S` on the algebraic classes of `Y` is a
positive multiple of the pull-back of a polarization `Q` of a target `Z` along an injective correspondence `Γ`, then
`S` is positive definite (MIN-A reduction; Milne's argument; AHM II, E1 of MUT). -/
theorem bridge_posDef (S : Matrix κ κ ℝ) (Q : Matrix ι ι ℝ) (Γ : Matrix ι κ ℝ) (c : ℝ)
    (hQ : Q.PosDef) (hΓ : Function.Injective Γ.mulVec) (hc : 0 < c) (hS : S = c • (Γᴴ * Q * Γ)) :
    S.PosDef := by
  rw [hS]; exact pol_twist _ (pol_sub Q Γ hQ hΓ) hc

/-- **Dissolution equivalence.** Let `Adm` be any class of admissible correspondences containing the diagonal. Then
`S` is positive definite iff it admits an admissible bridge into a polarized object. The wall is *exactly* an
existence problem; the content of the standard conjecture is that the target can be taken among known objects. -/
theorem dissolution_iff (Adm : Matrix κ κ ℝ → Prop) (hId : Adm 1) (S : Matrix κ κ ℝ) :
    S.PosDef ↔ ∃ Q Γ : Matrix κ κ ℝ, ∃ c : ℝ,
      Q.PosDef ∧ Adm Γ ∧ Function.Injective Γ.mulVec ∧ 0 < c ∧ S = c • (Γᴴ * Q * Γ) := by
  constructor
  · intro h
    refine ⟨S, 1, 1, h, hId, fun x y hxy => by simpa using hxy, one_pos, by simp⟩
  · rintro ⟨Q, Γ, c, hQ, -, hΓ, hc, hS⟩
    exact bridge_posDef S Q Γ c hQ hΓ hc hS

/-- **Known targets.** If every target in a class `Known` is polarized (this is what AHM II's theorems A, B, C and the
abelian case supply), then a bridge into `Known` gives positivity. -/
theorem bridge_known (Known : Matrix ι ι ℝ → Prop) (hKnown : ∀ Q, Known Q → Q.PosDef)
    (S : Matrix κ κ ℝ) (Q : Matrix ι ι ℝ) (Γ : Matrix ι κ ℝ) (c : ℝ)
    (hQ : Known Q) (hΓ : Function.Injective Γ.mulVec) (hc : 0 < c) (hS : S = c • (Γᴴ * Q * Γ)) :
    S.PosDef :=
  bridge_posDef S Q Γ c (hKnown Q hQ) hΓ hc hS

end bridge

/-! ## §4 The Kottwitz–Rosati criterion -/

section rosati

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Rosati trace form `tr(F S⁻¹ Fᵀ S)` on endomorphisms. -/
noncomputable def rosati (S F : Matrix n n ℝ) : ℝ := trace (F * S⁻¹ * Fᵀ * S)

/-- **Rank-one evaluation**: for `F = x ⊗ (S y)`, the Rosati form is `ψ(x,x)·ψ(y,y)`. -/
theorem rosati_rank_one (S : Matrix n n ℝ) (hS : S.IsSymm) (hdet : IsUnit S.det) (x y : n → ℝ) :
    rosati S (vecMulVec x (S *ᵥ y)) = (x ⬝ᵥ (S *ᵥ x)) * (y ⬝ᵥ (S *ᵥ y)) := by
  have hSt : Sᵀ = S := hS
  have hinv : S⁻¹ * S = 1 := nonsing_inv_mul S hdet
  have hv : (S *ᵥ y) ᵥ* S⁻¹ = y := by
    rw [← mulVec_transpose, transpose_nonsing_inv, hSt, mulVec_mulVec, hinv, one_mulVec]
  have h1 : vecMulVec x (S *ᵥ y) * S⁻¹ = vecMulVec x y := by
    rw [vecMulVec_mul, hv]
  have hxS : x ᵥ* S = S *ᵥ x := by
    rw [← mulVec_transpose, hSt]
  unfold rosati
  rw [h1, transpose_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, smul_vecMul,
    dotProduct_smul, smul_eq_mul, hxS]
  ring

/-- The Rosati form is the polarization `S ⊗ S⁻¹` evaluated on `vec F`. -/
theorem rosati_eq_kronecker (S : Matrix n n ℝ) (hB : (S⁻¹).IsSymm) (F : Matrix n n ℝ) :
    rosati S F = (fun p : n × n => F p.1 p.2) ⬝ᵥ ((S ⊗ₖ S⁻¹) *ᵥ (fun p : n × n => F p.1 p.2)) := by
  have hBt : ∀ j k, S⁻¹ j k = S⁻¹ k j := fun j k => by
    have := congrFun (congrFun hB k) j; simpa [transpose_apply] using this
  simp only [rosati, trace, diag]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  simp only [dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hBt c b, transpose_apply]; ring

/-- **Kottwitz–Rosati, forward direction**: a polarization makes the Rosati form positive definite. -/
theorem rosati_pos_of_posDef (S : Matrix n n ℝ) (hS : S.PosDef) (F : Matrix n n ℝ) (hF : F ≠ 0) :
    0 < rosati S F := by
  have hSi : (S⁻¹).PosDef := hS.inv
  have hB : (S⁻¹).IsSymm := by
    have := hSi.1; rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this; exact this
  rw [rosati_eq_kronecker S hB F]
  have hK := hS.kronecker hSi
  have hv : (fun p : n × n => F p.1 p.2) ≠ 0 := by
    intro h; apply hF; ext i j; exact congrFun h (i, j)
  have := hK.dotProduct_mulVec_pos hv
  simpa [star_trivial] using this

/-- **Kottwitz–Rosati, converse**: if the Rosati form is positive definite and `ψ(e,e) > 0` for one class `e`
(e.g. `e = 1`, `ψ(1,1) = deg L^d`), then `S` is positive definite. -/
theorem posDef_of_rosati_pos (S : Matrix n n ℝ) (hS : S.IsSymm) (hdet : IsUnit S.det) (e : n → ℝ)
    (he : 0 < e ⬝ᵥ (S *ᵥ e)) (hR : ∀ F : Matrix n n ℝ, F ≠ 0 → 0 < rosati S F) : S.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hS
  · intro x hx
    rw [star_trivial]
    have hSe : S *ᵥ e ≠ 0 := by
      intro h; rw [h, dotProduct_zero] at he; exact lt_irrefl _ he
    have hF : vecMulVec x (S *ᵥ e) ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hSe
      intro h
      have := congrFun (congrFun h i) j
      simp [vecMulVec_apply] at this
      rcases this with h' | h'
      · exact hi h'
      · exact hj h'
    have := hR _ hF
    rw [rosati_rank_one S hS hdet] at this
    by_contra hneg
    push Not at hneg
    nlinarith

/-- **Kottwitz–Rosati criterion.** For a nondegenerate symmetric form with one positive class, positive
definiteness (HSC) ⇔ positivity of the Rosati involution on endomorphisms (compactness of `Aut(M, ψ)` at `∞`). -/
theorem kottwitz_rosati_iff (S : Matrix n n ℝ) (hS : S.IsSymm) (hdet : IsUnit S.det) (e : n → ℝ)
    (he : 0 < e ⬝ᵥ (S *ᵥ e)) : S.PosDef ↔ ∀ F : Matrix n n ℝ, F ≠ 0 → 0 < rosati S F :=
  ⟨fun h F hF => rosati_pos_of_posDef S h F hF, posDef_of_rosati_pos S hS hdet e he⟩

end rosati

/-! ## §5 The unified Cartan principle -/

section cartan

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Unified Cartan principle (finite core).** Let `C` be a symmetric involution (a Weil operator: Hodge `h(i)` in
characteristic `0`, the Rosati involution in the abelian case, the duality permutation `Π_σ` on Satake parameters in
AHM II) and `U` an invertible coordinate change. Then `Uᵀ C U` is positive definite iff `C = 1`, i.e. iff the
operator is a Cartan involution acting trivially in the compact form. -/
theorem cartan_principle (C U : Matrix n n ℝ) (hC : C.IsSymm) (hCC : C * C = 1) (hU : IsUnit U.det) :
    (Uᴴ * C * U).PosDef ↔ C = 1 := by
  have hUinj : Function.Injective U.mulVec := mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det U).mpr hU)
  constructor
  · intro h
    have hV : Function.Injective (U⁻¹).mulVec :=
      mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det U hU))
    have h2 := h.conjTranspose_mul_mul_same hV
    have hUU : U * U⁻¹ = 1 := mul_nonsing_inv U hU
    have hUUh : (U⁻¹)ᴴ * Uᴴ = 1 := by rw [← conjTranspose_mul, hUU, conjTranspose_one]
    have e : (U⁻¹)ᴴ * (Uᴴ * C * U) * U⁻¹ = C := by
      calc (U⁻¹)ᴴ * (Uᴴ * C * U) * U⁻¹ = ((U⁻¹)ᴴ * Uᴴ) * C * (U * U⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = C := by rw [hUUh, hUU, Matrix.one_mul, Matrix.mul_one]
    rw [e] at h2
    have hsum : (C + 1).PosDef := h2.add PosDef.one
    have hunit : IsUnit (C + 1) := hsum.isUnit
    have hfac : (C - 1) * (C + 1) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hCC, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
      abel
    have : C - 1 = 0 := by
      have := congrArg (· * (C + 1)⁻¹) hfac
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)] using this
    exact sub_eq_zero.mp this
  · rintro rfl
    rw [Matrix.mul_one]
    exact PosDef.conjTranspose_mul_self U hUinj

end cartan

end MUT.Kernel

#print axioms MUT.Kernel.choose_two_add_four
#print axioms MUT.Kernel.finInv_add_four
#print axioms MUT.Kernel.finInv_mod_four
#print axioms MUT.Kernel.finInv_eq_iff
#print axioms MUT.Kernel.decide_le3
#print axioms MUT.Kernel.blind_rank4
#print axioms MUT.Kernel.hasse_barrier
#print axioms MUT.Kernel.blind_set_nontrivial
#print axioms MUT.Kernel.pol_sum
#print axioms MUT.Kernel.pol_tensor
#print axioms MUT.Kernel.pol_dual
#print axioms MUT.Kernel.pol_sub
#print axioms MUT.Kernel.pol_twist
#print axioms MUT.Kernel.bridge_posDef
#print axioms MUT.Kernel.dissolution_iff
#print axioms MUT.Kernel.bridge_known
#print axioms MUT.Kernel.rosati_rank_one
#print axioms MUT.Kernel.rosati_eq_kronecker
#print axioms MUT.Kernel.rosati_pos_of_posDef
#print axioms MUT.Kernel.posDef_of_rosati_pos
#print axioms MUT.Kernel.kottwitz_rosati_iff
#print axioms MUT.Kernel.cartan_principle
#print axioms MUT.Kernel.finInvU_eq_iff
#print axioms MUT.Kernel.hermitian_barrier
#print axioms MUT.Kernel.hasseInf_pair
#print axioms MUT.Kernel.hasseInf_eq
#print axioms MUT.Kernel.shadow_eq_finInv
#print axioms MUT.Kernel.not_posDef_of_neg
#print axioms MUT.Kernel.posDef_of_pos
#print axioms MUT.Kernel.hasse_barrier_forms
