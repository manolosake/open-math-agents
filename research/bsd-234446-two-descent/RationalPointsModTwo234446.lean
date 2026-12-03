-- SPDX-License-Identifier: Apache-2.0
import IdealNormDescent
import ValuationIdealSquare
import ClassGroupModTwo234446
import AllDescentValuations234446

/-! # The two-descent upper bound for 234446.a1

The ideal-class bound and the norm-one unit bound leave at most sixteen
possible classes. Even valuations put every rational point in this set.
-/

namespace LeftToSolve.BSD.Curve234446

open NumberField WeierstrassCurve
open scoped NumberField nonZeroDivisors

private theorem descentDegree : Module.finrank ℚ CubicField = 3 := by
  rw [Module.finrank_eq_card_basis reducedBasis, Fintype.card_fin]

private def torsionEquiv :
    {c : ClassGroup (𝓞 CubicField) // c^2=1} ≃ {a : AdditiveClassGroup // 2 • a = 0} where
  toFun c := ⟨Additive.ofMul c.val, c.property⟩
  invFun c := ⟨c.val.toMul, c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are at most sixteen norm-one squareclasses with even finite valuations. -/
theorem virtualClasses_le_sixteen : Finite (virtualNormClasses CubicField) ∧
    Nat.card (virtualNormClasses CubicField) ≤ 16 := by
  have odd : Odd (Module.finrank ℚ CubicField) := by rw [descentDegree]; decide
  let := (normOneUnitClasses_finite_and_card_le CubicField odd).1
  have hc : Nat.card {c : ClassGroup (𝓞 CubicField) // c^2=1} ≤ 4 := by
    rw [Nat.card_congr torsionEquiv]
    exact classGroup_two_torsion_card_le_four
  have hu := cubic_normOneUnitClasses_card_le_four CubicField descentDegree
  obtain ⟨hf,hh⟩ := virtualNormClasses_finite_and_card_le CubicField
  exact ⟨hf, hh.trans (Nat.mul_le_mul hc hu)⟩

private theorem shortPoint_mem (P : shortModel.Point) :
    (shortTwoDescent (-1267 : ℚ) 17230 P).toMul ∈ virtualNormClasses CubicField := by
  refine ⟨shortTwoDescent_norm_one _ _ P, ?_⟩
  cases P with
  | zero => exact ⟨1,1,rfl,by simp⟩
  | some x y h =>
      let z : CubicFieldˣ := Units.mk0 (shortDescentValue (-1267 : ℚ) 17230 x)
        (shortDescentValue_ne_zero _ _ x)
      obtain ⟨I,hI⟩ := principalIdeal_square_of_even_valuations CubicField z
        (fun v => descentValue_valuation_log_even v h.1)
      exact ⟨z,I,rfl,hI⟩

private theorem shortQuotient_mem (q : shortModel.Point ⧸
    (nsmulAddMonoidHom (α := shortModel.Point) 2).range) :
    (shortTwoDescentQuotient (-1267 : ℚ) 17230 q).toMul ∈ virtualNormClasses CubicField := by
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  exact shortPoint_mem P

/-- Every point of the original curve maps into a class with square principal ideal. -/
theorem twoDescent_mem_virtual (P : RationalPointsModDoubles) :
    (twoDescent P).toMul ∈ virtualNormClasses CubicField := shortQuotient_mem _

/-- The rational points on 234446.a1 modulo doubles form a finite group of order at most 16. -/
theorem rationalPointsModDoubles_le_sixteen : Finite RationalPointsModDoubles ∧
    Nat.card RationalPointsModDoubles ≤ 16 := by
  let f := fun P : RationalPointsModDoubles =>
    (⟨(twoDescent P).toMul, twoDescent_mem_virtual P⟩ : virtualNormClasses CubicField)
  have hi : Function.Injective f := by
    intro P Q h
    exact twoDescent_injective (congrArg Subtype.val h)
  let := virtualClasses_le_sixteen.1
  exact ⟨Finite.of_injective f hi,
    (Nat.card_le_card_of_injective f hi).trans virtualClasses_le_sixteen.2⟩

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.rationalPointsModDoubles_le_sixteen
