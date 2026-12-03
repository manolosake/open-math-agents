-- SPDX-License-Identifier: Apache-2.0
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
# Transport of the affine discriminant at an odd good prime

The discriminant of a fiber is a cubic in the first coordinate. A change of
Weierstrass model rescales the cubic by a square and permutes the first
coordinates. The first-coordinate shift is integral when 2 is a unit and
the scale and both models are integral. The cubic relation for `b₆` gives
the monic polynomial for the shift even in residue characteristic three.
-/

open scoped BigOperators Polynomial
open WeierstrassCurve

namespace LeftToSolve.BSD

def affineDiscriminant {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

theorem affineDiscriminant_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (C : VariableChange F) (x : F) :
    affineDiscriminant (C • W) x = (↑C.u⁻¹ : F) ^ 6 *
      affineDiscriminant W ((C.u : F) ^ 2 * x + C.r) := by
  simp only [affineDiscriminant, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp [C.u.ne_zero]
  ring

/-- An affine change of the argument and a sixth-power rescaling preserve the trace sum. -/
theorem quadraticChar_sum_eq_of_affine_change {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {D₀ D₁ : F → F} (u : Fˣ) (r : F)
    (hD : ∀ x, D₁ x = (↑u⁻¹ : F) ^ 6 * D₀ ((u : F) ^ 2 * x + r)) :
    (∑ x : F, quadraticChar F (D₁ x)) = ∑ x : F, quadraticChar F (D₀ x) := by
  let e : F ≃ F :=
    { toFun := fun x ↦ (u : F) ^ 2 * x + r
      invFun := fun y ↦ (y - r) / (u : F) ^ 2
      left_inv := fun x ↦ by field_simp [u.ne_zero]; ring
      right_inv := fun x ↦ by field_simp [u.ne_zero]; ring }
  apply Fintype.sum_equiv e
  intro x
  have hSquare : quadraticChar F ((↑u⁻¹ : F) ^ 6) = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul]
    exact quadraticChar_sq_one' (pow_ne_zero _ u⁻¹.ne_zero)
  rw [hD, map_mul, hSquare, one_mul]
  rfl

/-- The translation parameter in the first coordinate satisfies a monic cubic
when both models and the scaling factor are integral and 2 is invertible. -/
theorem integral_x_shift_of_b6 {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (M N : WeierstrassCurve R) (C : VariableChange K)
    (hChange : C • M.baseChange K = N.baseChange K)
    {u : R} (hu : algebraMap R K u = (C.u : K)) (hTwo : IsUnit (2 : R)) :
    IsIntegral R C.r := by
  let d : R := ↑((hTwo.unit ^ 2)⁻¹)
  have hFour : d * 4 = (1 : R) := by
    have hu4 : (↑(hTwo.unit ^ 2) : R) = 4 := by
      rw [Units.val_pow_eq_pow_val, hTwo.unit_spec]
      norm_num
    rw [← hu4]
    exact (hTwo.unit ^ 2).inv_mul
  let P : R[X] := Polynomial.X ^ 3 + Polynomial.C (d * M.b₂) * Polynomial.X ^ 2 +
    Polynomial.C (d * (2 * M.b₄)) * Polynomial.X + Polynomial.C (d * (M.b₆ - u ^ 6 * N.b₆))
  refine ⟨P, ?_, ?_⟩
  · unfold P
    monicity!
  have hFourK : (algebraMap R K d) * 4 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap R K) hFour
  have hb := variableChange_b₆ (M.baseChange K) C
  rw [hChange] at hb
  simp only [baseChange, map_b₂, map_b₄, map_b₆, Units.val_inv_eq_inv_val, ← hu] at hb
  have hb' : (algebraMap R K u) ^ 6 * algebraMap R K N.b₆ = algebraMap R K M.b₆ +
      2 * C.r * algebraMap R K M.b₄ + C.r ^ 2 * algebraMap R K M.b₂ + 4 * C.r ^ 3 := by
    rw [hb]
    field_simp [show algebraMap R K u ≠ 0 by rw [hu]; exact C.u.ne_zero]
  change Polynomial.aeval C.r P = 0
  simp only [P, map_add, map_mul, map_sub, map_pow, map_ofNat, Polynomial.aeval_X,
    Polynomial.aeval_C]
  linear_combination -(algebraMap R K d) * hb' - C.r ^ 3 * hFourK

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- A model with unit discriminant forces the chosen minimal model to have good reduction. -/
theorem chosenMinimal_hasGoodReduction_of_isUnit_disc {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (M : WeierstrassCurve R) (hM : IsUnit M.Δ) :
    ((M.baseChange K).minimal R).HasGoodReduction R := by
  let W := M.baseChange K
  let W₀ := W.minimal R
  let C := (W.exists_isMinimal R).choose
  have hC : C • W = W₀ := rfl
  have hInv : C⁻¹ • W₀ = W := by rw [← hC, inv_smul_smul]
  let : W.IsIntegral R := ⟨M, rfl⟩
  have hVal : (valuation_Δ_aux R W).val = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral R W]
    rw [show W.Δ = algebraMap R K M.Δ from M.map_Δ _,
      valuation_eq_one_iff_notMem]
    exact IsLocalRing.notMem_maximalIdeal.mpr hM
  have hIntInv : (C⁻¹ • W₀).IsIntegral R := by rwa [hInv]
  have hCompare : valuation_Δ_aux R ((1 : VariableChange K) • W₀) ≤
      valuation_Δ_aux R (C⁻¹ • W₀) := by
    change (valuation_Δ_aux R ((1 : VariableChange K) • W₀)).val ≤
      (valuation_Δ_aux R (C⁻¹ • W₀)).val
    rw [one_smul, hInv, hVal]
    exact (valuation_Δ_aux R W₀).property
  have hMax := (IsMinimal.val_Δ_maximal (R := R) (W := W₀)).2 hIntInv hCompare
  have hEq : (valuation_Δ_aux R W₀).val = 1 := by
    refine le_antisymm (valuation_Δ_aux R W₀).property ?_
    change (valuation_Δ_aux R (C⁻¹ • W₀)).val ≤
      (valuation_Δ_aux R ((1 : VariableChange K) • W₀)).val at hMax
    rwa [hInv, one_smul, hVal] at hMax
  rw [valuation_Δ_aux_eq_of_isIntegral R W₀] at hEq
  exact ⟨hEq⟩

private theorem algebraMap_inverse_unit {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (u : Rˣ) :
    algebraMap R K (↑u⁻¹ : R) = (algebraMap R K (u : R))⁻¹ :=
  Units.val_inv_eq_inv_val (Units.map (algebraMap R K).toMonoidHom u)

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- For two good models the first-coordinate part of the change descends to the
base ring when 2 is a unit. -/
theorem xChange_lifts_of_isUnit_disc {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M N : WeierstrassCurve R) (C : VariableChange K)
    (hChange : C • M.baseChange K = N.baseChange K) (hM : IsUnit M.Δ) (hN : IsUnit N.Δ)
    (hTwo : IsUnit (2 : R)) :
    ∃ u : Rˣ, ∃ r : R, algebraMap R K (u : R) = (C.u : K) ∧ algebraMap R K r = C.r := by
  have hΔ := variableChange_Δ (M.baseChange K) C
  rw [hChange] at hΔ
  simp only [baseChange, map_Δ, Units.val_inv_eq_inv_val] at hΔ
  have hΔN : algebraMap R K N.Δ ≠ 0 := (hN.map (algebraMap R K)).ne_zero
  have hPow : (C.u : K) ^ 12 = algebraMap R K (M.Δ * (↑hN.unit⁻¹ : R)) := by
    rw [map_mul, algebraMap_inverse_unit, hN.unit_spec, hΔ]
    field_simp [C.u.ne_zero, (hM.map (algebraMap R K)).ne_zero]
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (K := K) (x := (C.u : K)) (by decide : 0 < (12 : ℕ))
    (by rw [hPow]; exact isIntegral_algebraMap)
  have hAPow : a ^ 12 = M.Δ * (↑hN.unit⁻¹ : R) := by
    apply IsFractionRing.injective R K
    rw [map_pow, ha, hPow]
  have hA : IsUnit a := (isUnit_pow_iff (by decide : (12 : ℕ) ≠ 0)).mp <| by
    rw [hAPow]
    exact hM.mul (Units.isUnit _)
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral <|
    integral_x_shift_of_b6 M N C hChange ha hTwo
  exact ⟨hA.unit, r, by simpa only [hA.unit_spec] using ha, hr⟩

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum IsLocalRing in
/-- The selected minimal model has the same trace sum as the given good model
over the residue field of odd characteristic. -/
theorem chosenMinimal_traceSum_eq_goodModel {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (M : WeierstrassCurve R)
    [Fintype (ResidueField R)] [DecidableEq (ResidueField R)]
    (hM : IsUnit M.Δ) (hTwo : IsUnit (2 : R)) :
    (∑ x : ResidueField R, quadraticChar (ResidueField R)
      (affineDiscriminant (((M.baseChange K).minimal R).reduction R) x)) =
      ∑ x : ResidueField R, quadraticChar (ResidueField R) (affineDiscriminant (M.map (residue R)) x) := by
  let W := M.baseChange K
  let W₀ := W.minimal R
  let N := integralModel R W₀
  let C := (W.exists_isMinimal R).choose
  have hChange : C • W = N.baseChange K := (baseChange_integralModel_eq R W₀).symm
  have hGood := chosenMinimal_hasGoodReduction_of_isUnit_disc (K := K) M hM
  have hN : IsUnit N.Δ := by
    have hv := hGood.goodReduction
    change (IsDiscreteValuationRing.maximalIdeal R).valuation K W₀.Δ = 1 at hv
    rw [← integralModel_Δ_eq R W₀, valuation_eq_one_iff_notMem] at hv
    exact IsLocalRing.notMem_maximalIdeal.mp hv
  obtain ⟨u, r, hu, hr⟩ := xChange_lifts_of_isUnit_disc M N C hChange hM hN hTwo
  have hFormula (x : R) : affineDiscriminant N x =
      (↑u⁻¹ : R) ^ 6 * affineDiscriminant M ((u : R) ^ 2 * x + r) := by
    apply IsFractionRing.injective R K
    have h := affineDiscriminant_variableChange W C (algebraMap R K x)
    rw [hChange] at h
    simp only [affineDiscriminant, W, baseChange, map_b₂, map_b₄, map_b₆, map_add,
      map_mul, map_pow, map_ofNat, algebraMap_inverse_unit, hu, hr,
      Units.val_inv_eq_inv_val] at h ⊢
    exact h
  let u₀ := Units.map (residue R).toMonoidHom u
  refine quadraticChar_sum_eq_of_affine_change u₀ (residue R r) fun x ↦ ?_
  obtain ⟨y, rfl⟩ := residue_surjective (R := R) x
  have h := congrArg (residue R) (hFormula y)
  have hu₀ : ((u₀ : (ResidueField R)ˣ) : ResidueField R) = residue R (u : R) := rfl
  have hu₁ : (↑u₀⁻¹ : ResidueField R) = residue R (↑u⁻¹ : R) := rfl
  simpa only [reduction, N, W₀, W, affineDiscriminant, map_b₂, map_b₄, map_b₆, map_add,
    map_mul, map_pow, map_ofNat, hu₀, hu₁] using h

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.quadraticChar_sum_eq_of_affine_change
#print axioms LeftToSolve.BSD.integral_x_shift_of_b6
#print axioms LeftToSolve.BSD.chosenMinimal_hasGoodReduction_of_isUnit_disc
#print axioms LeftToSolve.BSD.xChange_lifts_of_isUnit_disc
#print axioms LeftToSolve.BSD.chosenMinimal_traceSum_eq_goodModel
