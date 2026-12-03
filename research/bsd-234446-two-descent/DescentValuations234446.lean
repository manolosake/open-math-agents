-- SPDX-License-Identifier: Apache-2.0
import TwoDescent234446
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Valuations at nonintegral coordinates in cubic two-descent

When the x-coordinate is nonintegral at a finite place, the leading
term of the Weierstrass cubic has strict valuation dominance. The
descent element has an even order there, including at ramified places.
-/

namespace LeftToSolve.BSD

section Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

private theorem valuation_cubic_eq_of_one_lt (v : Valuation K Γ₀)
    {A B x : K} (hA : v A ≤ 1) (hB : v B ≤ 1) (hx : 1 < v x) :
    v (x ^ 3 + A * x + B) = v (x ^ 3) := by
  have hCube : v x < v (x ^ 3) := by
    rw [map_pow]
    simpa only [pow_one] using (pow_lt_pow_right₀ hx (show 1 < 3 by decide))
  have hLinear : v (A * x) ≤ v x := by
    calc
      v (A * x) = v A * v x := map_mul v A x
      _ ≤ 1 * v x := mul_le_mul_of_nonneg_right hA (zero_le : 0 ≤ v x)
      _ = v x := one_mul _
  rw [add_assoc]
  apply v.map_add_eq_of_lt_left
  exact v.map_add_lt (hLinear.trans_lt hCube) (hB.trans_lt (hx.trans hCube))

private theorem valuation_natCast_le_one (v : Valuation K Γ₀) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih (by rw [map_one])

/-- A cubic root with integral coefficients is bounded in any such valuation. -/
theorem descentRoot_valuation_le_one (v : Valuation K Γ₀) {A B theta : K}
    (hA : v A ≤ 1) (hB : v B ≤ 1) (hTheta : theta ^ 3 + A * theta + B = 0) :
    v theta ≤ 1 := by
  by_contra! hThetaNonintegral
  have h := valuation_cubic_eq_of_one_lt v hA hB hThetaNonintegral
  rw [hTheta, map_zero, map_pow] at h
  exact (pow_ne_zero 3 (ne_of_gt (zero_lt_one.trans hThetaNonintegral))) h.symm

/-- Above a place where x is nonintegral, the descent value has square valuation.
The square root in the value group is the valuation of y divided by that of x. -/
theorem descentValuation_square_of_one_lt (v : Valuation K Γ₀) {A B x y theta : K}
    (hA : v A ≤ 1) (hB : v B ≤ 1)
    (hTheta : theta ^ 3 + A * theta + B = 0)
    (hPoint : y ^ 2 = x ^ 3 + A * x + B) (hx : 1 < v x) :
    IsSquare (v (x - theta)) := by
  have hThetaIntegral := descentRoot_valuation_le_one v hA hB hTheta
  have hSquare : (v y) ^ 2 = (v x) ^ 3 := by
    rw [← map_pow, hPoint, valuation_cubic_eq_of_one_lt v hA hB hx, map_pow]
  have hx₀ : v x ≠ 0 := ne_of_gt (zero_lt_one.trans hx)
  refine ⟨v y / v x, ?_⟩
  rw [v.map_sub_eq_of_lt_left (hThetaIntegral.trans_lt hx), ← pow_two, div_pow, hSquare]
  exact (eq_div_iff (pow_ne_zero 2 hx₀)).mpr (pow_succ' (v x) 2).symm

end Valuation

namespace Curve234446

open Polynomial

/-- The chosen root of the short Weierstrass cubic. -/
theorem descentRoot_equation :
    (AdjoinRoot.root (shortCubic (-1267 : ℚ) 17230) : CubicField) ^ 3 -
      1267 * AdjoinRoot.root (shortCubic (-1267 : ℚ) 17230) + 17230 = 0 := by
  let g := shortCubic (-1267 : ℚ) 17230
  have h := AdjoinRoot.mk_self (f := g)
  change AdjoinRoot.mk g (X ^ 3 + (C (-1267) * X + C 17230)) = 0 at h
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X,
    map_neg, map_ofNat] at h
  change (AdjoinRoot.root g : CubicField) ^ 3 -
    1267 * AdjoinRoot.root g + 17230 = 0
  linear_combination h

/-- For 234446.a1 the finite-place order of x minus the cubic root is even whenever
the x-coordinate of the short model is nonintegral at that place. -/
theorem descentValue_valuation_square_of_one_lt {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation CubicField Γ₀)
    {x y : ℚ} (hPoint : shortModel.Equation x y)
    (hx : 1 < v (algebraMap ℚ CubicField x)) :
    IsSquare (v (shortDescentValue (-1267 : ℚ) 17230 x)) := by
  have hA : v (-1267 : CubicField) ≤ 1 := by
    rw [v.map_neg]
    exact valuation_natCast_le_one v 1267
  have hB : v (17230 : CubicField) ≤ 1 := valuation_natCast_le_one v 17230
  refine descentValuation_square_of_one_lt v hA hB
    (y := algebraMap ℚ CubicField y)
    (theta := AdjoinRoot.root (shortCubic (-1267 : ℚ) 17230)) ?_ ?_ hx
  · simpa only [sub_eq_add_neg, neg_mul, add_assoc] using descentRoot_equation
  · rw [WeierstrassCurve.Affine.equation_iff] at hPoint
    simp only [shortModel, shortCurve] at hPoint
    have h : y ^ 2 = x ^ 3 - 1267 * x + 17230 := by linear_combination hPoint
    have hMap := congrArg (algebraMap ℚ CubicField) h
    change (algebraMap ℚ CubicField) y ^ 2 =
      (algebraMap ℚ CubicField) x ^ 3 + (-1267 : CubicField) *
        (algebraMap ℚ CubicField) x + 17230
    simpa only [map_pow, map_add, map_sub, map_mul, map_neg, map_ofNat,
      sub_eq_add_neg, neg_mul, add_assoc] using hMap

open scoped WithZero

/-- The additive finite-place order is even in the nonintegral-coordinate case. -/
theorem descentValue_valuation_log_even_of_one_lt (v : Valuation CubicField ℤᵐ⁰)
    {x y : ℚ} (hPoint : shortModel.Equation x y)
    (hx : 1 < v (algebraMap ℚ CubicField x)) :
    Even (WithZero.log (v (shortDescentValue (-1267 : ℚ) 17230 x))) := by
  obtain ⟨u, hu⟩ := descentValue_valuation_square_of_one_lt v hPoint hx
  refine ⟨WithZero.log u, ?_⟩
  rw [hu, ← pow_two, WithZero.log_pow, two_nsmul]

end Curve234446
end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.Curve234446.descentValue_valuation_log_even_of_one_lt
