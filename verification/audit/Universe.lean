import Mathlib

set_option linter.unusedSectionVars false

/-!
# AHM 2.0: the in-universe theorems (linear-algebra layer, SC 2.0 S4)

An object of the universe `𝔘` carries an alien uniformization `(J, W, Pet, 𝔅, Θ)`; its intersection form on algebraic
classes is `Pet ⊗ 𝔅` on each automorphic block (axiom UH1), the blocks are orthogonal (Hecke self-adjointness) and
exhaust the algebraic classes (UH2), and `𝔅` is positive definite in the tempered region (UH3, proved for the two
Shimura families in `RamanujanHodge.lean`).

* `U1_block` — **U1 on one block**: `Pet ⊗ 𝔅` is positive definite (Kronecker product).
* `U1_sum` — **U1 on an orthogonal sum of blocks**.
* `U3_nondeg` — **U3**: a positive definite intersection form is nondegenerate, so homological = numerical on the
  span (no nonzero class is numerically trivial).
* `U3_B_realization` — **U3, Lefschetz B (realization step)**: on a space with a basis of algebraic classes and an
  invertible Gram matrix `G`, every linear endomorphism `φ` is `C * G` for `C = φ * G⁻¹`, i.e. a combination
  `Σ C_{IJ} e_I ⊗ e_J` of exterior products of algebraic classes.
* `U5_hyperbolic` — **U5, the deficit atom**: a pair of Satake parameters off the unit circle contributes a
  hyperbolic plane `[[0, w], [w̄, 0]]`, `w ≠ 0`, which has negative determinant (one negative direction).
-/

open Matrix
open scoped ComplexOrder

namespace SC2.Universe

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **U1 on one block.** -/
theorem U1_block (Pet : Matrix m m ℂ) (Bz : Matrix n n ℂ) (hP : Pet.PosDef) (hB : Bz.PosDef) :
    (Matrix.kroneckerMap (· * ·) Pet Bz).PosDef :=
  hP.kronecker hB

/-- **U1 on an orthogonal sum of two blocks** (blocks for distinct Hecke eigensystems are orthogonal). -/
theorem U1_sum (A : Matrix m m ℝ) (B : Matrix n n ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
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

/-- **U3 (homological = numerical on the span).** -/
theorem U3_nondeg (G : Matrix n n ℝ) (hG : G.PosDef) (x : n → ℝ) (hx : ∀ y, y ⬝ᵥ (G *ᵥ x) = 0) : x = 0 := by
  by_contra h
  have := hG.dotProduct_mulVec_pos h
  rw [star_trivial, hx x] at this
  exact lt_irrefl _ this

/-- **U3 (Lefschetz B, realization step).** -/
theorem U3_B_realization (G φ : Matrix n n ℝ) (hG : IsUnit G) : ∃ C : Matrix n n ℝ, φ = C * G :=
  ⟨φ * G⁻¹, by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp hG), mul_one]⟩

/-- **U5 (the deficit atom).** -/
theorem U5_hyperbolic (w : ℂ) (hw : w ≠ 0) : (!![0, w; star w, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = -(star w * w) ∧
    star w * w ≠ 0 := by
  refine ⟨by simp [Matrix.det_fin_two]; ring, mul_ne_zero (star_ne_zero.mpr hw) hw⟩

end SC2.Universe

#print axioms SC2.Universe.U1_block
#print axioms SC2.Universe.U1_sum
#print axioms SC2.Universe.U3_nondeg
#print axioms SC2.Universe.U3_B_realization
#print axioms SC2.Universe.U5_hyperbolic

