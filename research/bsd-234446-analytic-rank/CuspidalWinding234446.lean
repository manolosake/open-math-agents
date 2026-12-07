-- SPDX-License-Identifier: Apache-2.0
import WeakBSDPeriod234446
import Mathlib

/-! The cusp difference [0]−[∞] at level 234446 is Eisenstein at 3 and 5.
Its image on the elliptic quotient is killed by 7 and 10. The coprimality
argument below kills the image exactly, before passing to real periods.
The final theorem records the geometric identifications still used as inputs. -/

namespace LeftToSolve.BSD.Cuspidal234446

/-- A determinant-one matrix with lower-left entry divisible by the level
maps the cusp 0 to i/ℓ via its right column. For all the nonzero numerator
representatives in the T₃ and T₅ correspondences, these matrices identify
the images with the cusp 0. -/
theorem cusp_representatives (ℓ i : ℕ) (hℓ : ℓ = 3 ∨ ℓ = 5) (hi : 0 < i) (hlt : i < ℓ) :
    ∃ a c : ℤ, Matrix.det (!![a, (i : ℤ); 234446 * c, (ℓ : ℤ)]) = 1 := by
  rcases hℓ with rfl | rfl
  · interval_cases i
    · exact ⟨78149, 1, by norm_num [Matrix.det_fin_two]⟩
    · exact ⟨312595, 2, by norm_num [Matrix.det_fin_two]⟩
  · interval_cases i
    · exact ⟨187557, 4, by norm_num [Matrix.det_fin_two]⟩
    · exact ⟨187557, 2, by norm_num [Matrix.det_fin_two]⟩
    · exact ⟨422003, 3, by norm_num [Matrix.det_fin_two]⟩
    · exact ⟨187557, 1, by norm_num [Matrix.det_fin_two]⟩

/-- Count affine points and the point at infinity directly on the integral
model, so the two Frobenius traces can also be checked independently. -/
private def pointCount (p : ℕ) [NeZero p] : ℕ := 1 +
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun z =>
    z.2 ^ 2 + z.1 * z.2 = z.1 ^ 3 - z.1 ^ 2 - 79 * z.1 + 289).card

theorem good_counts : pointCount 3 = 7 ∧ pointCount 5 = 10 := by decide

/-- `D` is the integral cusp divisor class and `φ` the newform quotient.
The first two identities express Hecke action on its degree-zero cusp
divisor; the last two are Hecke equivariance on the newform quotient. -/
theorem cusp_image_zero {J A : Type*} [AddCommGroup J] [AddCommGroup A]
    (T₃ T₅ : J →+ J) (φ : J →+ A) (D : J)
    (c₃ : T₃ D = (4 : ℤ) • D) (c₅ : T₅ D = (6 : ℤ) • D)
    (e₃ : φ (T₃ D) = (-3 : ℤ) • φ D) (e₅ : φ (T₅ D) = (-4 : ℤ) • φ D) : φ D = 0 := by
  rw [c₃, map_zsmul] at e₃
  rw [c₅, map_zsmul] at e₅
  have h₇ : (7 : ℤ) • φ D = 0 := by
    rw [show (7 : ℤ) = 4 - (-3) by norm_num, sub_zsmul, e₃, add_neg_cancel]
  have h₁₀ : (10 : ℤ) • φ D = 0 := by
    rw [show (10 : ℤ) = 6 - (-4) by norm_num, sub_zsmul, e₅, add_neg_cancel]
  calc φ D = (3 * 7 - 2 * 10 : ℤ) • φ D := by norm_num
       _ = 0 := by rw [sub_zsmul, mul_smul, mul_smul, h₇, h₁₀]; simp

/-- With the real uniformization of the optimal elliptic quotient and the
integration identity for the imaginary-axis path, the old period-lattice
assumption follows from the Hecke computations. -/
theorem central_and_rank_criterion (h : FourierFricke234446)
    {J A : Type*} [AddCommGroup J] [AddCommGroup A]
    (T₃ T₅ : J →+ J) (φ : J →+ A) (D : J) (uniformize : ℝ →+ A)
    (c₃ : T₃ D = (4 : ℤ) • D) (c₅ : T₅ D = (6 : ℤ) • D)
    (e₃ : φ (T₃ D) = (-3 : ℤ) • φ D) (e₅ : φ (T₅ D) = (-4 : ℤ) • φ D)
    (hk : uniformize.ker = AddSubgroup.zmultiples Period234446.realAGMPeriod)
    (path : uniformize Winding234446.winding = φ D) :
    fourierContinuation234446 h 1 = 0 ∧
      (WeierstrassCurve.Affine.NumberField.WeakBSD model234446Rat.toAffine ↔
        iteratedDeriv 2 (fourierContinuation234446 h) 1 = 0) := by
  have hw : Winding234446.winding ∈ uniformize.ker := by
    change uniformize Winding234446.winding = 0
    exact path.trans (cusp_image_zero T₃ T₅ φ D c₃ c₅ e₃ e₅)
  rw [hk, AddSubgroup.mem_zmultiples_iff] at hw
  obtain ⟨z, hz⟩ := hw
  have lattice : ∃ a : ℤ, 2 * Winding234446.winding = (a : ℝ) * Period234446.realAGMPeriod := by
    refine ⟨2 * z, ?_⟩
    rw [← hz, zsmul_eq_mul]
    push_cast
    ring
  exact ⟨Winding234446.central_value_zero_of_half_period h
      (by linarith only [Period234446.one_lt_realAGMPeriod]) lattice,
    weakBSD234446_iff_second_derivative_of_agm_lattice h lattice⟩

end LeftToSolve.BSD.Cuspidal234446

#print axioms LeftToSolve.BSD.Cuspidal234446.cusp_representatives
#print axioms LeftToSolve.BSD.Cuspidal234446.good_counts
#print axioms LeftToSolve.BSD.Cuspidal234446.cusp_image_zero
#print axioms LeftToSolve.BSD.Cuspidal234446.central_and_rank_criterion
