-- SPDX-License-Identifier: Apache-2.0
import UnitNormDescent

/-!
# Counting norm-one virtual units

For a principal fractional ideal which is a square, its ideal square root has
two-torsion ideal class. Two square roots in the same ideal class give elements
whose quotient is an integral unit up to a field square. This bounds the
number of field squareclasses without choosing generators of the ideal class group.
-/

open NumberField FractionalIdeal
open scoped NumberField nonZeroDivisors

namespace LeftToSolve.BSD
noncomputable section

variable (K : Type*) [Field K] [NumberField K]

private abbrev FractionalUnits := (FractionalIdeal (𝓞 K)⁰ K)ˣ

private def classOfIdeal : FractionalUnits K →* ClassGroup (𝓞 K) :=
  (ClassGroup.equiv K).symm.toMonoidHom.comp (QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range)

private def fieldClass : Kˣ →* UnitSquareClasses K := QuotientGroup.mk' _

private theorem classOfIdeal_one_iff (I : FractionalUnits K) :
    classOfIdeal K I = 1 ↔ ∃ z : Kˣ, toPrincipalIdeal (𝓞 K) K z = I := by
  change (ClassGroup.equiv K).symm (QuotientGroup.mk' _ I) = 1 ↔ _
  rw [← map_one (ClassGroup.equiv K).symm, (ClassGroup.equiv K).symm.injective.eq_iff]
  exact QuotientGroup.eq_one_iff _

private theorem findUnit (z : Kˣ) (h : toPrincipalIdeal (𝓞 K) K z = 1) :
    ∃ ε : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom ε = z := by
  have hs : spanSingleton (𝓞 K)⁰ (1 : K) = spanSingleton (𝓞 K)⁰ (z : K) := by
    rw [spanSingleton_one, ← coe_toPrincipalIdeal, h]
    rfl
  obtain ⟨ε,hε⟩ := spanSingleton_eq_spanSingleton.mp hs
  refine ⟨ε, Units.ext ?_⟩
  simpa [Units.smul_def, Algebra.smul_def] using hε

/-- Norm-one field squareclasses with square principal fractional ideal. -/
def virtualNormClasses : Set (UnitSquareClasses K) :=
  {s | squareClassNorm ℚ K s = 1 ∧ ∃ z : Kˣ, ∃ I : FractionalUnits K,
    fieldClass K z = s ∧ toPrincipalIdeal (𝓞 K) K z = I^2}

private theorem sameIdealClass {s t : virtualNormClasses K} {z w : Kˣ}
    {I J : FractionalUnits K} (hs : fieldClass K z = s.val) (ht : fieldClass K w = t.val)
    (hz : toPrincipalIdeal (𝓞 K) K z = I^2) (hw : toPrincipalIdeal (𝓞 K) K w = J^2)
    (hc : classOfIdeal K I = classOfIdeal K J) : s.val / t.val ∈ normOneUnitClasses K := by
  have hquot : classOfIdeal K (I/J) = 1 := by rw [map_div,hc,div_self']
  obtain ⟨a,ha⟩ := (classOfIdeal_one_iff K _).mp hquot
  have principal : toPrincipalIdeal (𝓞 K) K ((z/w)/a^2) = 1 := by
    rw [map_div,map_div,map_pow,hz,hw,ha,div_pow,div_self']
  obtain ⟨ε,hε⟩ := findUnit K _ principal
  have ha2 : fieldClass K (a^2) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a,rfl⟩
  constructor
  · refine ⟨ε, ?_⟩
    change fieldClass K (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε) = _
    rw [hε, map_div, ha2, _root_.div_one, map_div, hs, ht]
  · change squareClassNorm ℚ K (s.val/t.val) = 1
    rw [map_div, s.property.1, t.property.1, div_self']

/-- Unit squareclasses bound every fiber of the map to ideal classes killed by two. -/
theorem virtualNormClasses_finite_and_card_le [Finite (normOneUnitClasses K)] :
    Finite (virtualNormClasses K) ∧ Nat.card (virtualNormClasses K) ≤
      Nat.card {c : ClassGroup (𝓞 K) // c^2=1} * Nat.card (normOneUnitClasses K) := by
  classical
  have reps (s : virtualNormClasses K) := s.property.2
  choose z I hz hI using reps
  let cls (s : virtualNormClasses K) : {c : ClassGroup (𝓞 K) // c^2=1} :=
    ⟨classOfIdeal K (I s), by
      rw [← map_pow, ← hI]
      exact (classOfIdeal_one_iff K _).mpr ⟨z s,rfl⟩⟩
  let origin (s : virtualNormClasses K) : virtualNormClasses K :=
    Classical.choose (show ∃ t, cls t = cls s from ⟨s,rfl⟩)
  have ho (s : virtualNormClasses K) : cls (origin s) = cls s :=
    Classical.choose_spec (show ∃ t, cls t = cls s from ⟨s,rfl⟩)
  let delta (s : virtualNormClasses K) : normOneUnitClasses K :=
    ⟨s.val/(origin s).val, sameIdealClass K (hz s) (hz _) (hI s) (hI _)
      (congrArg Subtype.val (ho s).symm)⟩
  let encode := fun s => (cls s,delta s)
  have injective : Function.Injective encode := by
    intro s t he
    have hc : cls s = cls t := congrArg Prod.fst he
    have hor : origin s = origin t := by
      dsimp only [origin]
      congr 1
      rw [hc]
    have hd : (delta s).val = (delta t).val := congrArg (fun p => (p.2 : normOneUnitClasses K).val) he
    change s.val / (origin s).val = t.val / (origin t).val at hd
    rw [hor] at hd
    exact Subtype.ext (_root_.div_left_inj.mp hd)
  exact ⟨Finite.of_injective encode injective, by
    simpa only [Nat.card_prod] using Nat.card_le_card_of_injective encode injective⟩

end
end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.virtualNormClasses_finite_and_card_le
