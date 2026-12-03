import Mathlib

set_option linter.unusedSectionVars false

/-!
# MUT: the Arthur–Lefschetz layer (finite cores of Theorems 9.2, 9.5, 9.7 and 5.5 of AHM III)

* §1 **Spin-flip identity, `g = 4`** (Theorem 9.2). For every nonzero real `z`,
  `G₄(z + z⁻¹) = V(z) · F · V(z)ᵀ`, where `G₄` is the periodic Temperley–Lieb Gram matrix of AHM II
  (`SC2.RamanujanHodge.G4`, same entries, same order of the six half-curves), `V(z)` is the matrix of twisted singlet
  link vectors in the `S^z = 0` sector and `F` is the global spin flip. `det V(z) = −(z − 1)⁵ (z + 1)⁵ / z⁵`.
* §2 **Eisenstein reflection, `g = 4`** (Theorem 9.5). `F` is congruent to `diag(2,2,2,−2,−2,−2)`; hence for real
  `z ∉ {0, 1, −1}` (Arthur parameter `S₂`, `|T| > 2`) the Gram matrix `G₄(z + z⁻¹)` is congruent to that diagonal form:
  signature `(3, 3)`, the Hodge–Riemann signature of the middle cohomology of `(ℙ¹)⁴`, and it is not definite.
* §3 **String reversal** (Theorem 9.7): the involution `j ↦ m − 1 − j` of an Arthur string of length `m` moves
  `2⌊m/2⌋` points.
* §4 **Integral data see no more than rational data** (Theorem 5.5): the signature `n − 2s` modulo `8` (what the oddity
  formula fixes) determines exactly `s` modulo `4` (what the discriminant and the Hasse–Witt invariant fix).
-/

open Matrix

namespace MUT.Arthur

/-! ## §1 The spin-flip identity for `g = 4` -/

/-- The periodic Temperley–Lieb Gram matrix for `g = 4` (AHM II `SC2.RamanujanHodge.G4`, entries verbatim). -/
def G4m (T : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![4, T, -2, T ^ 2, -2 * T, T;
     T, 4, -2 * T, T, -2, T ^ 2;
     -2, -2 * T, 4, -2, T, -2 * T;
     T ^ 2, T, -2, 4, -2 * T, T;
     -2 * T, -2, T, -2 * T, 4, -2;
     T, T ^ 2, -2 * T, T, -2, 4]

/-- Twisted singlet link vectors of the six half-curves in the `S^z = 0` sector (`compute/spin_flip_g4_exact.py`). -/
noncomputable def Vz (z : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, -z, z⁻¹, z, -z⁻¹, 0;
     z ^ 2, -1, 0, 0, -1, (z ^ 2)⁻¹;
     -z, z, 0, 0, z⁻¹, -z⁻¹;
     0, -z, z, z⁻¹, -z⁻¹, 0;
     0, 1, -1, -1, 1, 0;
     1, -1, 0, 0, -1, 1]

/-- The global spin flip on the `S^z = 0` sector: the complement involution of the six 2-subsets of four nodes. -/
def Fc : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0]

/-- **Spin-flip identity, `g = 4`.** -/
theorem spin_flip_g4 (z : ℝ) (hz : z ≠ 0) : G4m (z + z⁻¹) = Vz z * Fc * (Vz z)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G4m, Vz, Fc, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply] <;>
    field_simp <;> ring

/-- **The determinant of the link-vector matrix.** -/
theorem det_Vz (z : ℝ) (hz : z ≠ 0) : (Vz z).det = -((z - 1) ^ 5 * (z + 1) ^ 5) / z ^ 5 := by
  rw [Matrix.det_succ_row_zero]
  simp [Vz, Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix, Fin.succAbove]
  field_simp
  ring

theorem Vz_det_ne_zero (z : ℝ) (hz : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ -1) : (Vz z).det ≠ 0 := by
  rw [det_Vz z hz]
  have a : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have b : z + 1 ≠ 0 := by intro h; apply h2; linarith
  have : (z - 1) ^ 5 * (z + 1) ^ 5 ≠ 0 := mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ b)
  exact div_ne_zero (neg_ne_zero.mpr this) (pow_ne_zero _ hz)

/-! ## §2 Eisenstein reflection for `g = 4` -/

/-- The basis `e_I ± e_{Iᶜ}` diagonalising the complement involution. -/
def Hb : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 1, 0, 0;
     0, 1, 0, 0, 1, 0;
     0, 0, 1, 0, 0, 1;
     0, 0, 1, 0, 0, -1;
     0, 1, 0, 0, -1, 0;
     1, 0, 0, -1, 0, 0]

def Dpm : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![2, 2, 2, -2, -2, -2]

/-- **The spin flip is hyperbolic**: `Hᵀ F H = diag(2, 2, 2, −2, −2, −2)`. -/
theorem Fc_hyperbolic : Hbᵀ * Fc * Hb = Dpm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hb, Fc, Dpm, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, Matrix.diagonal] <;> norm_num

theorem Hb_det : Hb.det = 8 := by
  simp [Hb, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  norm_num

/-- **Eisenstein reflection, `g = 4`.** For real `z ∉ {0, ±1}` there is an invertible `P` with
`Pᵀ G₄(z + z⁻¹) P = diag(2, 2, 2, −2, −2, −2)`. -/
theorem eisenstein_reflection_g4 (z : ℝ) (hz : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ -1) :
    ∃ P : Matrix (Fin 6) (Fin 6) ℝ, IsUnit P.det ∧ Pᵀ * G4m (z + z⁻¹) * P = Dpm := by
  have hV : IsUnit (Vz z).det := isUnit_iff_ne_zero.mpr (Vz_det_ne_zero z hz h1 h2)
  have hVt : IsUnit (Vz z)ᵀ.det := by rwa [det_transpose]
  refine ⟨((Vz z)ᵀ)⁻¹ * Hb, ?_, ?_⟩
  · rw [det_mul]
    refine (isUnit_nonsing_inv_det _ hVt).mul ?_
    rw [Hb_det]; norm_num
  · rw [spin_flip_g4 z hz]
    have e1 : (((Vz z)ᵀ)⁻¹ * Hb)ᵀ = Hbᵀ * (Vz z)⁻¹ := by
      rw [transpose_mul, transpose_nonsing_inv, transpose_transpose]
    rw [e1]
    have hl : (Vz z)⁻¹ * Vz z = 1 := nonsing_inv_mul _ hV
    have hr : (Vz z)ᵀ * ((Vz z)ᵀ)⁻¹ = 1 := mul_nonsing_inv _ hVt
    calc Hbᵀ * (Vz z)⁻¹ * (Vz z * Fc * (Vz z)ᵀ) * (((Vz z)ᵀ)⁻¹ * Hb)
        = Hbᵀ * ((Vz z)⁻¹ * Vz z) * Fc * ((Vz z)ᵀ * ((Vz z)ᵀ)⁻¹) * Hb := by simp only [Matrix.mul_assoc]
      _ = Dpm := by rw [hl, hr, Matrix.mul_one, Matrix.mul_one, Fc_hyperbolic]

theorem Dpm_not_posDef : ¬ Dpm.PosDef := by
  intro h
  have := h.dotProduct_mulVec_pos (x := Pi.single 3 1) (by simp)
  simp [Dpm, mulVec_diagonal, dotProduct, Fin.sum_univ_succ, Pi.single_apply] at this
  norm_num at this

/-- **Arthur parameter `S₂`, `g = 4`: the Gram matrix is not positive definite** (signature `(3, 3)` by
`eisenstein_reflection_g4`). This is the `|T| > 2` direction left numerical in AHM II for `d ≠ 4`, here for `d = 4`
as a congruence. -/
theorem G4_arthur_not_posDef (z : ℝ) (hz : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ -1) : ¬ (G4m (z + z⁻¹)).PosDef := by
  intro hG
  obtain ⟨P, hP, hPG⟩ := eisenstein_reflection_g4 z hz h1 h2
  have hinj : Function.Injective P.mulVec := mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det P).mpr hP)
  have := hG.conjTranspose_mul_mul_same hinj
  rw [conjTranspose_eq_transpose_of_trivial, hPG] at this
  exact Dpm_not_posDef this

/-! ## §3 String reversal -/

/-- The reversal of an Arthur string of length `m` (`γ_j ↦ γ_{m−1−j}`, the action of `σ : γ ↦ 1/γ̄`). -/
def rev (m : ℕ) (j : Fin m) : Fin m := ⟨m - 1 - j, by omega⟩

theorem rev_rev (m : ℕ) (j : Fin m) : rev m (rev m j) = j := by
  ext; simp [rev]; omega

/-- **The moved points of the reversal**: `2⌊m/2⌋` of them, i.e. `⌊m/2⌋` two-cycles. -/
theorem rev_moved_card (m : ℕ) : (Finset.univ.filter fun j : Fin m => rev m j ≠ j).card = 2 * (m / 2) := by
  have key : (Finset.univ.filter fun j : Fin m => rev m j ≠ j) =
      Finset.univ.filter fun j : Fin m => 2 * (j : ℕ) + 1 ≠ m := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, rev, ne_eq, Fin.ext_iff]; omega
  rw [key]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : (Finset.univ.filter fun j : Fin m => 2 * (j : ℕ) + 1 ≠ m) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [this, Finset.card_univ, Fintype.card_fin]; omega
  · have hsub : (Finset.univ.filter fun j : Fin m => 2 * (j : ℕ) + 1 ≠ m) =
        Finset.univ.erase ⟨k, by omega⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]
      omega
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega

/-! ## §4 Integral data: the signature modulo 8 is the negative index modulo 4 -/

/-- **Oddity versus Hasse–Witt.** For a form of rank `n` with negative index `s`, the signature `n − 2s` modulo `8`
determines, and is determined by, `s` modulo `4`. -/
theorem sig_mod8_iff (n s t : ℕ) :
    ((n : ℤ) - 2 * s) % 8 = ((n : ℤ) - 2 * t) % 8 ↔ s % 4 = t % 4 := by
  omega

/-! ## §5 Boosts of a hyperbolic plane (non-compactness of an indefinite orthogonal group) -/

/-- **Hyperbolic boosts.** For every nonzero real `t`, `diag(t, t⁻¹)` is an isometry of the hyperbolic plane
`!![0, 1; 1, 0]`; as `t` varies these isometries are unbounded, so the orthogonal group of an indefinite form is not
compact (Lemma 6.4 of AHM III). -/
theorem boost_isometry (t : ℝ) (ht : t ≠ 0) :
    (!![t, 0; 0, t⁻¹] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, 1; 1, 0] * !![t, 0; 0, t⁻¹] = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp

/-! ## §6 The sum of four squares and its negative (the integral Hasse barrier made explicit) -/

/-- Left multiplication by the quaternion `a + b i + c j + d k` in the basis `1, i, j, k`. -/
def quatL {R : Type*} [CommRing R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, -b, -c, -d;
     b, a, -d, c;
     c, d, a, -b;
     d, -c, b, a]

/-- **Euler's four-square identity, as a Gram identity**: `Lᵀ L = (a² + b² + c² + d²) · 1`. -/
theorem quat_gram {R : Type*} [CommRing R] (a b c d : R) :
    (quatL a b c d)ᵀ * quatL a b c d = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatL, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> ring

/-- **The flip.** If `a² + b² + c² + d² = −1` in a commutative ring `R`, left multiplication by the quaternion carries the
sum of four squares to its negative: `Lᵀ L = −1`. Over `ℤ_v` such `a, b, c, d` exist for every prime `v`, so the forms
`x₁² + x₂² + x₃² + x₄²` and `−(x₁² + x₂² + x₃² + x₄²)` are isometric over every `ℤ_v` (AHM III, Section 5). -/
theorem quat_flip {R : Type*} [CommRing R] (a b c d : R) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = -1) :
    (quatL a b c d)ᵀ * quatL a b c d = -1 := by
  rw [quat_gram, h, neg_one_smul]

/-- The determinant: `det L = (a² + b² + c² + d²)²`; in particular `L` is invertible when the norm is a unit. -/
theorem quat_det {R : Type*} [CommRing R] (a b c d : R) :
    (quatL a b c d).det = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
  simp [quatL, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  ring

/-- Modulo `8`, `−1 ≡ 7 = 2² + 1² + 1² + 1²`: the congruence from which Hensel's lemma produces a quaternion of norm `−1`
in `ℤ₂`. -/
theorem neg_one_four_squares_mod8 : ((2 : ZMod 8) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2) = -1 := by decide

end MUT.Arthur

#print axioms MUT.Arthur.quat_gram
#print axioms MUT.Arthur.quat_flip
#print axioms MUT.Arthur.quat_det
#print axioms MUT.Arthur.neg_one_four_squares_mod8
#print axioms MUT.Arthur.boost_isometry
#print axioms MUT.Arthur.spin_flip_g4
#print axioms MUT.Arthur.det_Vz
#print axioms MUT.Arthur.Vz_det_ne_zero
#print axioms MUT.Arthur.Fc_hyperbolic
#print axioms MUT.Arthur.Hb_det
#print axioms MUT.Arthur.eisenstein_reflection_g4
#print axioms MUT.Arthur.Dpm_not_posDef
#print axioms MUT.Arthur.G4_arthur_not_posDef
#print axioms MUT.Arthur.rev_rev
#print axioms MUT.Arthur.rev_moved_card
#print axioms MUT.Arthur.sig_mod8_iff
