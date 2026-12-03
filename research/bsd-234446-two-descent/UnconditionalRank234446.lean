-- SPDX-License-Identifier: Apache-2.0
import ExactTwoDescent234446
import EllipticCurves.MordellWeil

/-! # Unconditional algebraic rank of 234446.a1

The independent finite-generation input is Michael Stoll's formalization
of the Mordell–Weil theorem, at revision c4c72f486112ab61eca3b1a69135ec06789897f8.
The rank computation for this particular curve is supplied by the explicit
two-descent and rational points in ExactTwoDescent234446.
-/

namespace LeftToSolve.BSD.Curve234446
open scoped TensorProduct

/-- The algebraic rank of the original integral model of 234446.a1 equals four. -/
theorem algebraic_rank_four : Module.finrank ℤ curve.Point = 4 := by
  let : Module.Finite ℤ curve.Point := Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField (W := curve))
  exact algebraic_rank_eq_four

/-- The same assertion in the rationalized rank convention. -/
theorem rationalized_rank_four : Module.rank ℚ (ℚ ⊗[ℤ] curve.Point) = 4 := by
  let : Module.Finite ℤ curve.Point := Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField (W := curve))
  rw [(TensorProduct.isBaseChange ℤ curve.Point ℚ).rank_eq,
    ← Module.finrank_eq_rank ℤ curve.Point, algebraic_rank_four]
  rfl

/-- The n = 4 case of the number-field existence question, with the same
rational tensor-product rank as its formal statement. -/
theorem number_field_curve_rank_four :
    ∃ (K : Type) (fieldK : Field K),
      letI : Field K := fieldK
      letI : DecidableEq K := Classical.decEq K
      NumberField K ∧ ∃ E : WeierstrassCurve K, E.IsElliptic ∧
        Module.rank ℚ (ℚ ⊗[ℤ] E.toAffine.Point) = (4 : Cardinal) := by
  refine ⟨ℚ, inferInstance, inferInstance, curve, inferInstance, ?_⟩
  rw [show Classical.decEq ℚ = instDecidableEqRat from Subsingleton.elim _ _]
  exact rationalized_rank_four

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.algebraic_rank_four
#print axioms LeftToSolve.BSD.Curve234446.rationalized_rank_four

#print axioms LeftToSolve.BSD.Curve234446.number_field_curve_rank_four
