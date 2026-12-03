-- SPDX-License-Identifier: Apache-2.0
import IntegralMinimalChange
import Reduction234446Audit
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# The two multiplicative local Euler polynomials of 234446.a1

The splitting condition in Mathlib uses the tangent polynomial of the chosen
minimal model. The integral coordinate change allows this condition to be
evaluated on the given model over each of the two residue fields.
-/

open IsLocalRing Polynomial WeierstrassCurve

namespace LeftToSolve.BSD

private noncomputable def tangentPolynomial {R : Type*} [CommRing R] (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private theorem tangentPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) (f : R →+* S) :
    tangentPolynomial (W.map f) = (tangentPolynomial W).map f := by
  simp [tangentPolynomial, map_ofNat]

private theorem tangentPolynomial_degree {F : Type*} [Field F] (W : WeierstrassCurve F)
    (h₄ : W.c₄ ≠ 0) : (tangentPolynomial W).degree = 2 := by
  rw [tangentPolynomial, sub_eq_add_neg, ← Polynomial.C_neg]
  exact degree_quadratic h₄

private theorem tangentPolynomial_splits_iff {F : Type*} [Field F] (W : WeierstrassCurve F)
    (h₄ : W.c₄ ≠ 0) :
    (tangentPolynomial W).Splits ↔ ∃ x, (tangentPolynomial W).eval x = 0 := by
  have degree := tangentPolynomial_degree W h₄
  exact ⟨fun h ↦ h.exists_eval_eq_zero (degree.trans_ne (by decide)),
    fun ⟨x, hx⟩ ↦ Splits.of_degree_eq_two degree hx⟩

private theorem tangentPolynomial_eval_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (D : VariableChange F) (x : F) :
    (tangentPolynomial (D • W)).eval x = (↑D.u⁻¹ : F) ^ 6 *
      (tangentPolynomial W).eval ((D.u : F) * x + D.s) := by
  simp only [tangentPolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  unfold c₄
  field_simp [D.u.ne_zero]
  ring

private theorem tangentPolynomial_splits_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (D : VariableChange F) (h₄ : W.c₄ ≠ 0) :
    (tangentPolynomial (D • W)).Splits ↔ (tangentPolynomial W).Splits := by
  have h₄' : (D • W).c₄ ≠ 0 := by
    rw [variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ D.u⁻¹.ne_zero) h₄
  rw [tangentPolynomial_splits_iff _ h₄', tangentPolynomial_splits_iff _ h₄]
  constructor
  · rintro ⟨x, hx⟩
    rw [tangentPolynomial_eval_variableChange] at hx
    exact ⟨_, (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ D.u⁻¹.ne_zero)⟩
  · rintro ⟨x, hx⟩
    refine ⟨(x - D.s) / (D.u : F), ?_⟩
    rw [tangentPolynomial_eval_variableChange,
      show (D.u : F) * ((x - D.s) / (D.u : F)) + D.s = x by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ D.u.ne_zero, sub_add_cancel], hx, mul_zero]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
private theorem localPolynomial_eq_of_multiplicative_model {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (M : WeierstrassCurve R)
    [IsMinimal R (M.baseChange K)] (hΔ : (M.baseChange K).Δ ≠ 0)
    (hΔ₀ : residue R M.Δ = 0) (h₄ : residue R M.c₄ ≠ 0) :
    letI := Classical.propDecidable
    (M.baseChange K).localPolynomial R =
      if (tangentPolynomial (M.map (residue R))).Splits then 1 - X else 1 + X := by
  classical
  let W := M.baseChange K
  let W₀ := W.minimal R
  let N := W₀.integralModel R
  obtain ⟨D, hD⟩ := chosenMinimal_integralChange M hΔ
  change D • M = N at hD
  have hΔ₀' : residue R N.Δ = 0 := by
    rw [← hD, variableChange_Δ, map_mul, hΔ₀, mul_zero]
  have h₄' : residue R N.c₄ ≠ 0 := by
    rw [← hD, variableChange_c₄, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (D.u⁻¹.isUnit.map (residue R)).ne_zero) h₄
  have hMult : W₀.HasMultiplicativeReduction R := by
    refine ⟨?_, ?_⟩
    · rw [← integralModel_Δ_eq R W₀, valuation_lt_one_iff_mem]
      exact (residue_eq_zero_iff N.Δ).mp hΔ₀'
    · rw [← integralModel_c₄_eq R W₀, valuation_eq_one_iff_notMem]
      exact fun h ↦ h₄' ((residue_eq_zero_iff N.c₄).mpr h)
  have hSplit : W₀.HasSplitMultiplicativeReduction R ↔
      (tangentPolynomial (M.map (residue R))).Splits := by
    have hSlope : ((tangentPolynomial N).map (residue R)).Splits ↔
        (tangentPolynomial (M.map (residue R))).Splits := by
      rw [← tangentPolynomial_map, ← hD, ← map_variableChange]
      exact tangentPolynomial_splits_variableChange _ _ (by simpa only [map_c₄] using h₄)
    rw [hasSplitMultiplicativeReduction_iff]
    exact ⟨fun ⟨_, h⟩ ↦ hSlope.mp h, fun h ↦ ⟨hMult, hSlope.mpr h⟩⟩
  unfold WeierstrassCurve.localPolynomial
  change (if W₀.HasGoodReduction R then _ else
    if W₀.HasSplitMultiplicativeReduction R then _ else
    if W₀.HasMultiplicativeReduction R then _ else _) = _
  simp only [hMult.not_hasGoodReduction, hMult, if_false, if_true]
  rw [hSplit]

private theorem localPolynomial234446_eq_of_bad_prime
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K] (p : ℕ) [Fact p.Prime]
    (e : ResidueField R ≃+* ZMod p)
    (hΔ₀ : (model234446Mod p).Δ = 0) (h₄ : (model234446Mod p).c₄ ≠ 0) :
    letI := Classical.propDecidable
    ((model234446Int.map (Int.castRingHom R)).baseChange K).localPolynomial R =
      if (tangentPolynomial (model234446Mod p)).Splits then 1 - X else 1 + X := by
  classical
  let M := model234446Int.map (Int.castRingHom R)
  let : IsMinimal R (M.baseChange K) := model234446_minimal R K
  have hΔ : (M.baseChange K).Δ ≠ 0 := by
    simp only [M, baseChange, map_Δ, model234446_discriminant]
    change (algebraMap R K) ((4 * 117223 : ℤ) : R) ≠ 0
    rw [map_intCast]
    norm_num
  have hModel : (M.map (residue R)).map e.toRingHom = model234446Mod p := by
    ext <;> simp [M, model234446Int, model234446Mod, map_ofNat]
  have hΔ₀' : residue R M.Δ = 0 := by
    rw [← hModel, map_Δ, map_Δ] at hΔ₀
    exact e.injective (hΔ₀.trans e.map_zero.symm)
  have h₄' : residue R M.c₄ ≠ 0 := by
    intro h
    apply h₄
    rw [← hModel, map_c₄, map_c₄, h, map_zero]
  have hMap : (tangentPolynomial (M.map (residue R))).map e.toRingHom =
      tangentPolynomial (model234446Mod p) := by rw [← tangentPolynomial_map, hModel]
  have hSplit : (tangentPolynomial (M.map (residue R))).Splits ↔
      (tangentPolynomial (model234446Mod p)).Splits := by
    rw [← hMap]
    exact ⟨fun h ↦ h.map e.toRingHom, fun h ↦
      h.of_splits_map e.toRingHom (fun y _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩)⟩
  rw [localPolynomial_eq_of_multiplicative_model M hΔ hΔ₀' h₄', hSplit]

/-- At the nonsplit multiplicative prime 2, the local polynomial is `1 + X`. -/
theorem localPolynomial234446_at_two
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K] (e : ResidueField R ≃+* ZMod 2) :
    ((model234446Int.map (Int.castRingHom R)).baseChange K).localPolynomial R = 1 + X := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h₄ : (model234446Mod 2).c₄ ≠ 0 := by decide
  have hSplit : ¬ (tangentPolynomial (model234446Mod 2)).Splits := by
    rw [tangentPolynomial_splits_iff _ h₄]
    rintro ⟨x, hx⟩
    simp only [tangentPolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    fin_cases x <;> exact (by decide : ¬ (_ : ZMod 2) = 0) hx
  rw [localPolynomial234446_eq_of_bad_prime R K 2 e (by decide) h₄, if_neg hSplit]

/-- At the split multiplicative prime 117223, the local polynomial is `1 - X`. -/
theorem localPolynomial234446_at_117223
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K] (e : ResidueField R ≃+* ZMod 117223) :
    ((model234446Int.map (Int.castRingHom R)).baseChange K).localPolynomial R = 1 - X := by
  let : Fact (Nat.Prime 117223) := ⟨prime117223⟩
  have h₄ : (model234446Mod 117223).c₄ ≠ 0 := by decide
  have hSplit : (tangentPolynomial (model234446Mod 117223)).Splits := by
    rw [tangentPolynomial_splits_iff _ h₄]
    refine ⟨16587, ?_⟩
    simp only [tangentPolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide
  rw [localPolynomial234446_eq_of_bad_prime R K 117223 e (by decide) h₄, if_pos hSplit]

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.localPolynomial234446_at_two
#print axioms LeftToSolve.BSD.localPolynomial234446_at_117223
