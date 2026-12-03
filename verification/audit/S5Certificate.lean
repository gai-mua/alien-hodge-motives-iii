import Mathlib

/-!
# SC 2.0 S5: the finite certificate for the quaternionic Shimura fourfold `X/F̄₃`

`F = ℚ(ζ₁₆)⁺ = ℚ[y]/(y⁴ − 4y² + 2)`, `p = 3` inert (`N𝔭 = 81`). `B'` is the definite quaternion algebra over `F`
ramified at the four real places, at `𝔮₁ | 7` (norm 49) and at `𝔮₂ | 2` (norm 2). Its maximal order has class number
5, every class has unit group `±1`, and the mass is `5` (`gp/s5_brandt.gp`). The Brandt matrix of `T₃` is `T3` below.

* `T3_diag` — `T3 · P = P · diag(82, −8, −8, −16, −16)` with `det P = 20`, so the cuspidal Hecke eigenvalues at
  `𝔭 = (3)` are `−8, −8, −16, −16`.
* `ramanujan_strict` — `|a| < 2·√81 = 18` for these eigenvalues; in Tian–Xiao normalization `T = a/9 ∈ (−2, 2)`.
* `generic` — `a²/81 ∉ ℤ`, so `α/β` is not a root of unity (Kronecker), which is the Tian–Xiao genericity.
* `prim_onedim_pos` — on the trivial-character part (products `eᵢeⱼ` of the four partial Hodge classes, with
  `e₁e₂e₃e₄ = v > 0`) the intersection form is positive definite on primitive classes.
-/

open Matrix

namespace SC2.S5

/-- The Brandt matrix of `T_{(3)}` on the class set (5 classes). -/
def T3 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![10, 18, 18, 18, 18;
     18, 6, 18, 18, 22;
     18, 18, 6, 22, 18;
     18, 18, 22, 6, 18;
     18, 22, 18, 18, 6]

/-- An integral eigenbasis (columns). -/
def P : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 2, 0, 0;
     1, -1, 0, 0, 1;
     1, 1, -1, 1, 0;
     1, 1, -1, -1, 0;
     1, -1, 0, 0, -1]

def D : Matrix (Fin 5) (Fin 5) ℤ := diagonal ![82, -8, -8, -16, -16]

theorem T3_symm : T3ᵀ = T3 := by decide

theorem T3_diag : T3 * P = P * D := by decide

set_option maxRecDepth 200000 in
theorem P_det : P.det = 20 := by decide

/-- Row sums are `N𝔭 + 1 = 82` (the constant function is the trivial-character eigenvector). -/
theorem T3_rowsum : T3 *ᵥ (fun _ => (1 : ℤ)) = fun _ => 82 := by decide

/-- The cuspidal eigenvalues. -/
def cusp : List ℤ := [-8, -8, -16, -16]

theorem ramanujan_strict : ∀ a ∈ cusp, a ^ 2 < 4 * 81 := by decide

/-- Tian–Xiao genericity: `a² / 81` is not an integer (so `a²/N𝔭` is not an algebraic integer). -/
theorem generic : ∀ a ∈ cusp, ¬ ((81 : ℤ) ∣ a ^ 2) := by decide

theorem T_in_interval : ∀ a ∈ cusp, -2 < (a : ℝ) / 9 ∧ (a : ℝ) / 9 < 2 := by
  intro a ha
  simp only [cusp, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> norm_num

theorem T_ne_zero : ∀ a ∈ cusp, (a : ℝ) / 9 ≠ 0 := by
  intro a ha
  simp only [cusp, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> norm_num

/-- **The trivial-character part.** Coordinates `x = (x₁₂, x₁₃, x₁₄, x₂₃, x₂₄, x₃₄)` on `span{eᵢeⱼ}`; the
intersection form is `2v(x₁₂x₃₄ + x₁₃x₂₄ + x₁₄x₂₃)` (`eᵢ² = 0`, `e₁e₂e₃e₄ = v`), and `x` is primitive iff
`L·x = 0` with `L = Σ eᵢ`, i.e. the four triple sums vanish. Then the form is positive on nonzero primitive `x`. -/
theorem prim_onedim_pos (v : ℝ) (hv : 0 < v) (x12 x13 x14 x23 x24 x34 : ℝ)
    (h123 : x12 + x13 + x23 = 0) (h124 : x12 + x14 + x24 = 0)
    (h134 : x13 + x14 + x34 = 0) (h234 : x23 + x24 + x34 = 0)
    (hx : (x12, x13, x14, x23, x24, x34) ≠ (0, 0, 0, 0, 0, 0)) :
    0 < 2 * v * (x12 * x34 + x13 * x24 + x14 * x23) := by
  have e34 : x34 = x12 := by linarith
  have e24 : x24 = x13 := by linarith
  have e23 : x23 = x14 := by linarith
  have e14 : x14 = -x12 - x13 := by linarith
  have hform : x12 * x34 + x13 * x24 + x14 * x23 = x12 ^ 2 + x13 ^ 2 + (x12 + x13) ^ 2 := by
    rw [e34, e24, e23, e14]; ring
  rw [hform]
  have hne : x12 ≠ 0 ∨ x13 ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    apply hx
    have h14 : x14 = 0 := by rw [e14, h1, h2]; ring
    rw [e34, e24, e23, h14, h1, h2]
  have hq : 0 < x12 ^ 2 + x13 ^ 2 + (x12 + x13) ^ 2 := by
    rcases hne with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg x13, sq_nonneg (x12 + x13)]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg x12, sq_nonneg (x12 + x13)]
  positivity

end SC2.S5

#print axioms SC2.S5.T3_diag
#print axioms SC2.S5.generic
#print axioms SC2.S5.prim_onedim_pos

#print axioms SC2.S5.T3_symm
#print axioms SC2.S5.P_det
#print axioms SC2.S5.T3_rowsum
#print axioms SC2.S5.ramanujan_strict
#print axioms SC2.S5.T_in_interval
#print axioms SC2.S5.T_ne_zero
