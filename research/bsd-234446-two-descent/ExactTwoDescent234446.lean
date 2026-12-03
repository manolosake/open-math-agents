-- SPDX-License-Identifier: Apache-2.0
import RationalPointsModTwo234446
import RankCertificate234446
import RankFromDoubles

namespace LeftToSolve.BSD.Curve234446

open RankLowerBound234446 (generators coefficients_even_of_double)

/-- The four explicit points have sixteen distinct subset sums modulo doubles. -/
theorem rationalPointsModDoubles_card_eq_sixteen : Nat.card RationalPointsModDoubles = 16 := by
  classical
  let q := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := curve.Point) 2).range
  let c (v : Fin 4 → Bool) (i : Fin 4) : ℤ := if v i then 1 else 0
  let gen (i : Fin 4) : curve.Point := generators i
  let S (v : Fin 4 → Bool) : curve.Point := ∑ i, c v i • gen i
  let f (v : Fin 4 → Bool) : RationalPointsModDoubles := q (S v)
  have inj : Function.Injective f := by
    intro v w he
    have hz : q (S v-S w) = 0 := by rw [map_sub, show q (S v) = q (S w) from he, sub_self]
    obtain ⟨P,hP⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    let d := fun i => c v i - c w i
    have diff : (∑ i, d i • gen i) = S v-S w := by
      dsimp only [d,S]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
    have isDouble : (∑ i, d i • gen i) = P + P :=
      diff.trans (hP.symm.trans (two_nsmul P))
    have parity := coefficients_even_of_double d P isDouble
    funext i
    have h := parity i
    cases hv : v i <;> cases hw : w i <;> first | rfl | norm_num [d,c,hv,hw] at h
  let := rationalPointsModDoubles_le_sixteen.1
  apply le_antisymm rationalPointsModDoubles_le_sixteen.2
  simpa using Nat.card_le_card_of_injective f inj


/-- With Mordell–Weil finite generation as an explicit hypothesis, the
algebraic rank in the convention of the BSD statement equals four. -/
theorem algebraic_rank_eq_four [Module.Finite ℤ curve.Point] :
    Module.finrank ℤ curve.Point = 4 := by
  let := rationalPointsModDoubles_le_sixteen.1
  have bound := pow_finrank_le_card_mod_doubles curve.Point
  change 2^Module.finrank ℤ curve.Point ≤ Nat.card RationalPointsModDoubles at bound
  rw [rationalPointsModDoubles_card_eq_sixteen] at bound
  let : Module.Finite ℤ RankLowerBound234446.curve.Point := (inferInstance : Module.Finite ℤ curve.Point)
  refine le_antisymm ?_ RankLowerBound234446.rank_at_least_four
  by_contra! h
  have g : 2^5 ≤ 2^Module.finrank ℤ curve.Point := Nat.pow_le_pow_right (by decide) h
  omega

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.rationalPointsModDoubles_card_eq_sixteen

#print axioms LeftToSolve.BSD.Curve234446.algebraic_rank_eq_four
