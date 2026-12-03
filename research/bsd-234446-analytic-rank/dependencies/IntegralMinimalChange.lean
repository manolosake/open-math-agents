-- SPDX-License-Identifier: Apache-2.0
import GoodModelReduction

/-!
# Integral changes between minimal Weierstrass models

The valuation of the discriminant determines the valuation of the scale.
The relations for `b₆` and `b₈` give complementary monic equations for the
first translation parameter, including in residue characteristic two.
-/

open scoped Polynomial
open WeierstrassCurve

namespace LeftToSolve.BSD

section Integral

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable (M N : WeierstrassCurve R) (C : VariableChange K)
variable (hC : C • M.baseChange K = N.baseChange K)
variable {u : Rˣ} (hu : algebraMap R K (u : R) = (C.u : K))

include hC hu

private theorem integral_x_shift_of_b8 (hThree : IsUnit (3 : R)) :
    IsIntegral R C.r := by
  let d : R := ↑hThree.unit⁻¹
  have hd : d * 3 = 1 := by
    rw [← hThree.unit_spec]
    exact hThree.unit.inv_mul
  have hdK : algebraMap R K d * 3 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap R K) hd
  let P : R[X] := Polynomial.X ^ 4 + Polynomial.C (d * M.b₂) * Polynomial.X ^ 3 +
    Polynomial.C M.b₄ * Polynomial.X ^ 2 + Polynomial.C M.b₆ * Polynomial.X +
    Polynomial.C (d * (M.b₈ - (u : R) ^ 8 * N.b₈))
  refine ⟨P, ?_, ?_⟩
  · unfold P
    monicity!
  have h := variableChange_b₈ (M.baseChange K) C
  rw [hC] at h
  simp only [baseChange, map_b₂, map_b₄, map_b₆, map_b₈, Units.val_inv_eq_inv_val, ← hu] at h
  have hb : (algebraMap R K (u : R)) ^ 8 * algebraMap R K N.b₈ = algebraMap R K M.b₈ +
      3 * C.r * algebraMap R K M.b₆ + 3 * C.r ^ 2 * algebraMap R K M.b₄ +
      C.r ^ 3 * algebraMap R K M.b₂ + 3 * C.r ^ 4 := by
    rw [h]
    field_simp [show algebraMap R K (u : R) ≠ 0 by rw [hu]; exact C.u.ne_zero]
  change Polynomial.aeval C.r P = 0
  simp only [P, map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  linear_combination -(algebraMap R K d) * hb -
    (C.r ^ 4 + algebraMap R K M.b₄ * C.r ^ 2 + algebraMap R K M.b₆ * C.r) * hdK

private theorem integral_y_linear_shift {r : R} (hr : algebraMap R K r = C.r) :
    IsIntegral R C.s := by
  let P : R[X] := Polynomial.X ^ 2 + Polynomial.C M.a₁ * Polynomial.X +
    Polynomial.C ((u : R) ^ 2 * N.a₂ - M.a₂ - 3 * r)
  refine ⟨P, ?_, ?_⟩
  · unfold P
    monicity!
  have h := variableChange_a₂ (M.baseChange K) C
  rw [hC] at h
  simp only [baseChange, map_a₂, map_a₁, Units.val_inv_eq_inv_val, ← hu] at h
  have ha : (algebraMap R K (u : R)) ^ 2 * algebraMap R K N.a₂ =
      algebraMap R K M.a₂ - C.s * algebraMap R K M.a₁ + 3 * C.r - C.s ^ 2 := by
    rw [h]
    field_simp [show algebraMap R K (u : R) ≠ 0 by rw [hu]; exact C.u.ne_zero]
  change Polynomial.aeval C.s P = 0
  simp only [P, map_add, map_mul, map_sub, map_pow, map_ofNat, Polynomial.aeval_X,
    Polynomial.aeval_C, hr]
  linear_combination ha

private theorem integral_y_constant_shift {r : R} (hr : algebraMap R K r = C.r) :
    IsIntegral R C.t := by
  let P : R[X] := Polynomial.X ^ 2 + Polynomial.C (M.a₃ + r * M.a₁) * Polynomial.X +
    Polynomial.C ((u : R) ^ 6 * N.a₆ - (M.a₆ + r * M.a₄ + r ^ 2 * M.a₂ + r ^ 3))
  refine ⟨P, ?_, ?_⟩
  · unfold P
    monicity!
  have h := variableChange_a₆ (M.baseChange K) C
  rw [hC] at h
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    Units.val_inv_eq_inv_val, ← hu] at h
  have ha : (algebraMap R K (u : R)) ^ 6 * algebraMap R K N.a₆ =
      algebraMap R K M.a₆ + C.r * algebraMap R K M.a₄ + C.r ^ 2 * algebraMap R K M.a₂ +
      C.r ^ 3 - C.t * algebraMap R K M.a₃ - C.t ^ 2 -
      C.r * C.t * algebraMap R K M.a₁ := by
    rw [h]
    field_simp [show algebraMap R K (u : R) ≠ 0 by rw [hu]; exact C.u.ne_zero]
  change Polynomial.aeval C.t P = 0
  simp only [P, map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, hr]
  linear_combination ha

end Integral

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- Two integral models with the same nonzero discriminant valuation are related
by an integral coordinate change whenever they are related over the fraction field. -/
theorem integralChange_of_equal_discriminant_valuation {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (M N : WeierstrassCurve R) (C : VariableChange K)
    (hC : C • M.baseChange K = N.baseChange K)
    (hΔ : (M.baseChange K).Δ ≠ 0)
    (hVal : (maximalIdeal R).valuation K (M.baseChange K).Δ =
      (maximalIdeal R).valuation K (N.baseChange K).Δ) :
    ∃ C₀ : VariableChange R, C₀.baseChange K = C ∧ C₀ • M = N := by
  let v := (maximalIdeal R).valuation K
  have hPow : v (↑C.u⁻¹ : K) ^ 12 = 1 := by
    have h := variableChange_Δ (M.baseChange K) C
    rw [hC] at h
    rw [h, map_mul, map_pow] at hVal
    exact (mul_right_cancel₀ ((Valuation.ne_zero_iff _).mpr hΔ)
      (hVal.symm.trans (one_mul _).symm))
  have hInv : v (↑C.u⁻¹ : K) = 1 := by
    rcases lt_trichotomy (v (↑C.u⁻¹ : K)) 1 with h | h | h
    · have := pow_lt_one₀ (zero_le : 0 ≤ v (↑C.u⁻¹ : K)) h (by decide : 12 ≠ 0)
      rw [hPow] at this
      exact (lt_irrefl _ this).elim
    · exact h
    · have := one_lt_pow₀ h (by decide : 12 ≠ 0)
      rw [hPow] at this
      exact (lt_irrefl _ this).elim
  have hUnit : (C.u : K) ∈ MonoidHom.mker v := by
    change v (C.u : K) = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at hInv
    exact hInv
  rw [show v = (maximalIdeal R).valuation K from rfl, mker_valuation_eq_isUnitSubmonoid] at hUnit
  obtain ⟨a, ha, haC⟩ := hUnit
  have ha' : IsUnit a := ha
  let u : Rˣ := IsUnit.unit ha'
  have hu : algebraMap R K (u : R) = (C.u : K) := by
    unfold u
    rw [IsUnit.unit_spec]
    exact haC
  have hr : IsIntegral R C.r := by
    by_cases hTwo : IsUnit (2 : R)
    · exact integral_x_shift_of_b6 M N C hC hu hTwo
    · have hTwo₀ : IsLocalRing.residue R (2 : R) = 0 := by
        by_contra h
        exact hTwo ((IsLocalRing.residue_ne_zero_iff_isUnit (2 : R)).mp h)
      have hThree : IsUnit (3 : R) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp <| by
        rw [show (3 : R) = 2 + 1 by norm_num, map_add, hTwo₀, map_one, zero_add]
        exact one_ne_zero
      exact integral_x_shift_of_b8 M N C hC hu hThree
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hr
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (integral_y_linear_shift M N C hC hu hr)
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (integral_y_constant_shift M N C hC hu hr)
  let C₀ : VariableChange R := ⟨u, r, s, t⟩
  have hLift : C₀.baseChange K = C := by
    apply VariableChange.ext
    · exact Units.ext hu
    · exact hr
    · exact hs
    · exact ht
  refine ⟨C₀, hLift, ?_⟩
  apply map_injective (IsFractionRing.injective R K)
  change (C₀ • M).map (algebraMap R K) = N.map (algebraMap R K)
  rw [← map_variableChange]
  change C₀.baseChange K • M.baseChange K = N.baseChange K
  rwa [hLift]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- The chosen minimal equation has a reduction isomorphic to that of the given
minimal integral equation. -/
theorem chosenMinimal_integralChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve R) [IsMinimal R (M.baseChange K)] (hΔ : (M.baseChange K).Δ ≠ 0) :
    ∃ C₀ : VariableChange R, C₀ • M = ((M.baseChange K).minimal R).integralModel R := by
  let W := M.baseChange K
  let W₀ := W.minimal R
  let C := (W.exists_isMinimal R).choose
  have hC : C • W = W₀ := rfl
  have hInv : C⁻¹ • W₀ = W := by rw [← hC, inv_smul_smul]
  have hInt : IsIntegral R (C • W) := hC ▸ inferInstanceAs (IsIntegral R W₀)
  have hIntInv : IsIntegral R (C⁻¹ • W₀) := hInv ▸ inferInstanceAs (IsIntegral R W)
  let a := valuation_Δ_aux R W
  let b := valuation_Δ_aux R W₀
  have hAB : a = b := by
    rcases le_total a b with h | h
    · have h' : valuation_Δ_aux R ((1 : VariableChange K) • W) ≤
          valuation_Δ_aux R (C • W) := by simpa only [one_smul, hC] using h
      have hBA := (IsMinimal.val_Δ_maximal (R := R) (W := W)).2 hInt h'
      exact le_antisymm h (by simpa only [one_smul, hC] using hBA)
    · have h' : valuation_Δ_aux R ((1 : VariableChange K) • W₀) ≤
          valuation_Δ_aux R (C⁻¹ • W₀) := by simpa only [one_smul, hInv] using h
      have hAB := (IsMinimal.val_Δ_maximal (R := R) (W := W₀)).2 hIntInv h'
      exact le_antisymm (by simpa only [one_smul, hInv] using hAB) h
  have hVal := congrArg Subtype.val hAB
  simp only [a, b, valuation_Δ_aux_eq_of_isIntegral] at hVal
  let N := W₀.integralModel R
  have hN : N.baseChange K = W₀ := baseChange_integralModel_eq R W₀
  obtain ⟨C₀, _, hModel⟩ := integralChange_of_equal_discriminant_valuation M N C
    (hC.trans hN.symm) hΔ (by rw [hN]; exact hVal)
  exact ⟨C₀, hModel⟩

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.integralChange_of_equal_discriminant_valuation
#print axioms LeftToSolve.BSD.chosenMinimal_integralChange
