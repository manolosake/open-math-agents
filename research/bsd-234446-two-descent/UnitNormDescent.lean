-- SPDX-License-Identifier: Apache-2.0
import Mathlib
import TwoDescent234446

/-!
# Norm-one unit squareclasses in an odd-degree descent field

Dirichlet's unit theorem writes a unit as a root of unity times powers of
fundamental units. Modulo squares only the parity of each exponent remains.
In odd degree the two possible torsion signs have different rational norm
squareclasses, so at most one sign contributes to the norm-one subgroup.
-/

open NumberField
open scoped NumberField

namespace LeftToSolve.BSD

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- The image in the field squareclass group of a unit of the integer ring. -/
def integralUnitClass : (𝓞 K)ˣ →* UnitSquareClasses K :=
  (QuotientGroup.mk' _).comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

def normOneUnitClasses : Subgroup (UnitSquareClasses K) :=
  (integralUnitClass K).range ⊓ (squareClassNorm ℚ K).ker

omit [NumberField K] in
private theorem unitClass_sq (u : (𝓞 K)ˣ) : (integralUnitClass K u)^2 = 1 := by
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u, by simp⟩

private theorem zpow_parity {G : Type*} [CommGroup G] {g : G} (h : g^2 = 1) (z : ℤ) :
    g^z = if z % 2 = 0 then 1 else g := by
  have two : g^(2 : ℤ) = 1 := by exact_mod_cast h
  have dec : z = 2*(z/2)+z%2 := by omega
  calc
    g^z = g^(2*(z/2)+z%2) := congrArg (g ^ ·) dec
    _ = g^(z%2) := by rw [zpow_add, zpow_mul, two]; simp
    _ = _ := by split_ifs with hz; · simp [hz]
                · have h₁ : z%2=1 := by omega
                  simp [h₁]

private def parityProduct (bits : Fin (NumberField.Units.rank K) → Bool) :
    UnitSquareClasses K :=
  ∏ i, if bits i then integralUnitClass K (NumberField.Units.fundSystem K i) else 1

private theorem unitClass_candidates (odd : Odd (Module.finrank ℚ K)) (u : (𝓞 K)ˣ) :
    ∃ bits, integralUnitClass K u = parityProduct K bits ∨
      integralUnitClass K u = integralUnitClass K (-1) * parityProduct K bits := by
  classical
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  let bits := fun i => decide (e i % 2 ≠ 0)
  refine ⟨bits, ?_⟩
  have prod_eq : (∏ i, (integralUnitClass K (NumberField.Units.fundSystem K i))^(e i)) =
      parityProduct K bits := by
    apply Finset.prod_congr rfl
    intro i _
    rw [zpow_parity (G := UnitSquareClasses K)
      (g := integralUnitClass K (NumberField.Units.fundSystem K i))
      (unitClass_sq K _) (e i)]
    by_cases hi : e i % 2 = 0 <;> simp [bits,hi]
  rw [hu, map_mul, map_prod]
  simp_rw [map_zpow, prod_eq]
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank odd ζ with h | h
  · left
    rw [h, map_one]
    exact one_mul (parityProduct K bits)
  · right; rw [h]

private theorem norm_minus_one_nontrivial (odd : Odd (Module.finrank ℚ K)) :
    squareClassNorm ℚ K (integralUnitClass K (-1)) ≠ 1 := by
  let u : ℚˣ := Units.map (Algebra.norm ℚ : K →* ℚ)
    (Units.map (algebraMap (𝓞 K) K).toMonoidHom (-1))
  change QuotientGroup.mk' _ u ≠ 1
  intro h
  obtain ⟨v,hv⟩ := (QuotientGroup.eq_one_iff _).mp h
  have hu : (u : ℚ) = -1 := by
    change Algebra.norm ℚ (-1 : K) = -1
    rw [show (-1 : K) = algebraMap ℚ K (-1) by simp, Algebra.norm_algebraMap]
    exact odd.neg_one_pow
  have hs := congrArg (fun w : ℚˣ => (w : ℚ)) hv
  change (v : ℚ)^2 = (u : ℚ) at hs
  rw [hu] at hs
  nlinarith [sq_nonneg (v : ℚ)]

/-- The unit contribution to odd-degree two-descent has at most one class
for each parity vector of Dirichlet fundamental units. -/
theorem normOneUnitClasses_finite_and_card_le (odd : Odd (Module.finrank ℚ K)) :
    Finite (normOneUnitClasses K) ∧ Nat.card (normOneUnitClasses K) ≤ 2 ^ NumberField.Units.rank K := by
  classical
  have cover (s : normOneUnitClasses K) :
      ∃ bits, s.val = parityProduct K bits ∨
        s.val = integralUnitClass K (-1) * parityProduct K bits := by
    obtain ⟨u,hu⟩ := s.property.1
    exact hu ▸ unitClass_candidates K odd u
  choose bits spec using cover
  have separating : Function.Injective bits := by
    intro s t he
    apply Subtype.ext
    have oneS : squareClassNorm ℚ K s.val = 1 := s.property.2
    have oneT : squareClassNorm ℚ K t.val = 1 := t.property.2
    have hs := spec s
    rw [he] at hs
    rcases hs with hs | hs <;> rcases spec t with ht | ht
    · exact hs.trans ht.symm
    · rw [hs] at oneS
      rw [ht, map_mul, oneS, mul_one] at oneT
      exact (norm_minus_one_nontrivial K odd oneT).elim
    · rw [ht] at oneT
      rw [hs, map_mul, oneT, mul_one] at oneS
      exact (norm_minus_one_nontrivial K odd oneS).elim
    · exact hs.trans ht.symm
  exact ⟨Finite.of_injective bits separating, by
    simpa using Nat.card_le_card_of_injective bits separating⟩

/-- Four is an upper bound for the unit contribution in any cubic field. -/
theorem cubic_normOneUnitClasses_card_le_four (degree : Module.finrank ℚ K = 3) :
    Nat.card (normOneUnitClasses K) ≤ 4 := by
  have odd : Odd (Module.finrank ℚ K) := by rw [degree]; decide
  have hr := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  have hc := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  have small : NumberField.Units.rank K ≤ 2 := by unfold NumberField.Units.rank; omega
  calc
    _ ≤ 2 ^ NumberField.Units.rank K := (normOneUnitClasses_finite_and_card_le K odd).2
    _ ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) small
    _ = 4 := rfl

namespace Curve234446

open Polynomial

private theorem cubic_degree : Module.finrank ℚ CubicField = 3 := by
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {shortCubic (-1267 : ℚ) 17230}) = 3
  rw [finrank_quotient_span_eq_natDegree]
  unfold shortCubic
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact natDegree_linear_le.trans_lt (by omega)

local instance descentNumberField : NumberField CubicField where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.of_basis (AdjoinRoot.powerBasisAux irreducible_shortCubic.ne_zero)

/-- For the descent field of 234446.a1 itself, at most four field squareclasses
arise from units with square rational norm. -/
theorem descent_unit_classes_le_four : Nat.card (normOneUnitClasses CubicField) ≤ 4 :=
  cubic_normOneUnitClasses_card_le_four CubicField cubic_degree

end Curve234446

end
end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.Curve234446.descent_unit_classes_le_four
