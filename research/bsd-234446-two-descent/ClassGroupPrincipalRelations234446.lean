-- SPDX-License-Identifier: Apache-2.0
import ClassGroupRelationResidues234446
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Principal ideal factorizations for the 234446.a1 descent field

Every recorded prime power divides the corresponding principal ideal.
The powers are pairwise relatively prime and their product has the
same absolute norm as the principal ideal.
-/

namespace LeftToSolve.BSD.Curve234446

open NumberField
open scoped NumberField nonZeroDivisors

set_option maxRecDepth 100000 in
private theorem rationalPrime_pairs_distinct : ∀ (i : Fin relationNormWitnesses.length)
    (j k : RelationFactorIndex i), j ≠ k →
      (smallPrimeLabels.get (relationFactorLabelIndex i j)).rationalPrime ≠
        (smallPrimeLabels.get (relationFactorLabelIndex i k)).rationalPrime := by
  decide +kernel

/-- The actual prime power associated to one principal relation entry. -/
noncomputable def relationFactorIdealPower (i : Fin relationNormWitnesses.length)
    (j : RelationFactorIndex i) : Ideal (𝓞 CubicField) :=
  (smallPrimeIdealAt (relationFactorLabelIndex i j)).val ^
    ((relationNormWitnesses.get i).factorPowers.get j).2

private theorem relationFactorIdealPower_pairwise (i : Fin relationNormWitnesses.length) :
    Pairwise fun j k : RelationFactorIndex i =>
      IsRelPrime (relationFactorIdealPower i j) (relationFactorIdealPower i k) := by
  intro j k hjk
  let Pj := smallPrimeIdealAt (relationFactorLabelIndex i j)
  let Pk := smallPrimeIdealAt (relationFactorLabelIndex i k)
  have hRel : IsRelPrime Pj.val Pk.val := by
    apply Pj.property.1.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hDvd
    have hEq : Pj.val = Pk.val := associated_iff_eq.mp
      (Pj.property.1.irreducible.associated_of_dvd Pk.property.1.irreducible hDvd)
    have hNorm := congrArg (fun I : Ideal (𝓞 CubicField) => (I.under ℤ).absNorm) hEq
    change ((smallPrimeIdealAt (relationFactorLabelIndex i j)).val.under ℤ).absNorm =
      ((smallPrimeIdealAt (relationFactorLabelIndex i k)).val.under ℤ).absNorm at hNorm
    simp only [smallPrimeIdealAt_under_norm] at hNorm
    exact rationalPrime_pairs_distinct i j k hjk hNorm
  exact hRel.pow

theorem ideal_eq_of_dvd_of_absNorm_eq {I J : Ideal (𝓞 CubicField)}
    (hDiv : J ∣ I) (hNorm : I.absNorm = J.absNorm) (hNZ : I.absNorm ≠ 0) : I = J := by
  obtain ⟨T, hT⟩ := hDiv
  have hNormJ := Nat.pos_of_ne_zero (hNorm ▸ hNZ)
  have hNormT : T.absNorm = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hNormJ
    rw [mul_one, ← map_mul, ← hT, hNorm]
  rw [hT, Ideal.absNorm_eq_one_iff.mp hNormT, ← Ideal.one_eq_top, mul_one]

/-- The principal ideal of each explicit element is exactly the product in its certificate. -/
theorem relationWitness_span_eq_prod (i : Fin relationNormWitnesses.length) :
    Ideal.span {(relationNormWitnesses.get i).element} = ∏ j, relationFactorIdealPower i j := by
  let w := relationNormWitnesses.get i
  let I : Ideal (𝓞 CubicField) := Ideal.span {w.element}
  let S : Ideal (𝓞 CubicField) := ∏ j, relationFactorIdealPower i j
  have hDiv : S ∣ I := by
    apply Fintype.prod_dvd_of_isRelPrime (relationFactorIdealPower_pairwise i)
    intro j
    have hMultip := relationWitness_prime_multiplicity i j
    unfold relationFactorIdealPower
    rw [← hMultip]
    exact pow_multiplicity_dvd _ _
  have hNorm : I.absNorm = S.absNorm := by
    simp only [I, S, Ideal.absNorm_span_singleton, map_prod, relationFactorIdealPower, map_pow]
    exact relationWitness_absNorm_finprod i
  have hNZ : I.absNorm ≠ 0 := by
    rw [show I = Ideal.span {w.element} from rfl, Ideal.absNorm_span_singleton]
    exact Int.natAbs_ne_zero.mpr (relationWitness_fieldNorm_ne_zero i)
  exact ideal_eq_of_dvd_of_absNorm_eq hDiv hNorm hNZ

theorem classProduct_eq_one_of_span_eq_prod {ι : Type*} [Fintype ι]
    (k : ι → Fin smallPrimeLabels.length) (e : ι → ℕ) (a : 𝓞 CubicField)
    (hSpan : Ideal.span {a} = ∏ j, (smallPrimeIdealAt (k j)).val ^ e j) :
    ∏ j, smallPrimeClassAt (k j) ^ e j = 1 := by
  let R := 𝓞 CubicField
  let I : (Ideal R)⁰ := ∏ j, smallPrimeIdealNonzeroAt (k j) ^ e j
  have hI : I.val = Ideal.span {a} := by
    rw [hSpan]
    change (nonZeroDivisors (Ideal R)).subtype (∏ j, smallPrimeIdealNonzeroAt (k j) ^ e j) = _
    simp only [map_prod, map_pow, Submonoid.subtype_apply, smallPrimeIdealNonzeroAt]
  have hPrincipal : I.val.IsPrincipal := by
    rw [hI]
    infer_instance
  calc
    _ = ClassGroup.mk0 I := by simp only [I, map_prod, map_pow, smallPrimeClassAt]
    _ = 1 := (ClassGroup.mk0_eq_one_iff I.property).mpr hPrincipal

/-- Each explicit factorization gives a relation among the indexed class group generators. -/
theorem relationWitness_classProduct_eq_one (i : Fin relationNormWitnesses.length) :
    ∏ j : RelationFactorIndex i, smallPrimeClassAt (relationFactorLabelIndex i j) ^
      ((relationNormWitnesses.get i).factorPowers.get j).2 = 1 :=
  classProduct_eq_one_of_span_eq_prod _ _ _ (relationWitness_span_eq_prod i)

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.relationWitness_span_eq_prod
#print axioms LeftToSolve.BSD.Curve234446.relationWitness_classProduct_eq_one
