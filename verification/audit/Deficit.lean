import Mathlib

/-!
# SC 2.0, Theorem A-U: the duality-involution form `U Π U*` (positivity ⇔ temperedness)

For the unitary family, `(−1)^{n−1} M / s_n = U Π_σ U*` exactly, where `U` is the Lagrange coefficient matrix and
`Π_σ` is the permutation matrix of the duality involution `σ : γ ↦ 1/γ̄` on the Satake parameters
(`tools/htx_gram.py`; THEOREMS-ABC-v2 §A-U). Tempered means `σ = id`.

* `permForm_posDef_iff` — for an involution `σ`, `Π_σ` is positive definite iff `σ = id`.
* `deficit_posDef_iff` — for invertible `U`: `U Π_σ U*` is positive definite iff `σ = id`
  (Hodge standard conjecture on the π-part ⇔ tempered).
-/

open Matrix
open scoped ComplexOrder

namespace SC2.Deficit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The permutation matrix of `σ` (entry `(a, b)` is `1` iff `σ a = b`). -/
def permForm (σ : Equiv.Perm n) : Matrix n n ℂ := fun a b => if σ a = b then 1 else 0

theorem permForm_one : permForm (1 : Equiv.Perm n) = 1 := by
  ext a b
  simp only [permForm, Equiv.Perm.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

theorem permForm_mulVec (σ : Equiv.Perm n) (x : n → ℂ) : permForm σ *ᵥ x = fun a => x (σ a) := by
  funext a
  simp [mulVec, dotProduct, permForm]

/-- A nontrivial 2-cycle gives a negative direction. -/
theorem permForm_neg_dir (σ : Equiv.Perm n) (hσ : ∀ a, σ (σ a) = a) (i : n) (hi : σ i ≠ i) :
    ¬ (permForm σ).PosDef := by
  intro h
  have hji : σ (σ i) = i := hσ i
  have hij : i ≠ σ i := fun e => hi e.symm
  let x : n → ℂ := Pi.single i 1 - Pi.single (σ i) 1
  have hx : x ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [x, Pi.single_apply, hij] at this
  have hpos := h.dotProduct_mulVec_pos hx
  have hval : star x ⬝ᵥ (permForm σ *ᵥ x) = -2 := by
    rw [permForm_mulVec, dotProduct]
    rw [Fintype.sum_eq_add i (σ i) hij]
    · simp [x, Pi.single_apply, hij, Ne.symm hij, hji]
      norm_num
    · rintro c ⟨hc1, hc2⟩
      have hxc : x c = 0 := by simp [x, Pi.single_apply, hc1, hc2]
      simp [hxc]
  rw [hval] at hpos
  norm_num at hpos

/-- **`Π_σ` is positive definite iff `σ = id`** (for involutions). -/
theorem permForm_posDef_iff (σ : Equiv.Perm n) (hσ : ∀ a, σ (σ a) = a) :
    (permForm σ).PosDef ↔ σ = 1 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    exact permForm_neg_dir σ hσ i hi h
  · rintro rfl; rw [permForm_one]; exact PosDef.one

/-- **Positivity ⇔ temperedness.** -/
theorem deficit_posDef_iff (U : Matrix n n ℂ) (hU : IsUnit U) (σ : Equiv.Perm n) (hσ : ∀ a, σ (σ a) = a) :
    (U * permForm σ * Uᴴ).PosDef ↔ σ = 1 := by
  rw [← Matrix.star_eq_conjTranspose, Matrix.IsUnit.posDef_star_right_conjugate_iff hU]
  exact permForm_posDef_iff σ hσ

end SC2.Deficit

#print axioms SC2.Deficit.deficit_posDef_iff

#print axioms SC2.Deficit.permForm_one
#print axioms SC2.Deficit.permForm_mulVec
#print axioms SC2.Deficit.permForm_neg_dir
#print axioms SC2.Deficit.permForm_posDef_iff
