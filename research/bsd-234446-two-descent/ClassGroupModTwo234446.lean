-- SPDX-License-Identifier: Apache-2.0
import ClassGroupMatrix234446
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The class group modulo squares for the 234446.a1 descent field

The indexed classes give 46 generators of the quotient. The 44 checked
relations among those classes are independent, so the quotient has
dimension at most two over the field with two elements.
-/

namespace LeftToSolve.BSD.Curve234446

open NumberField
open scoped NumberField

abbrev AdditiveClassGroup := Additive (ClassGroup (𝓞 CubicField))

/-- The subgroup of doubles in the additive model of the ideal class group. -/
noncomputable def classDoubles : AddSubgroup AdditiveClassGroup :=
  (nsmulAddMonoidHom 2 : AdditiveClassGroup →+ AdditiveClassGroup).range

abbrev ClassGroupModTwo := AdditiveClassGroup ⧸ classDoubles

noncomputable instance : Module (ZMod 2) ClassGroupModTwo :=
  QuotientAddGroup.zmodModule (by
    intro x
    change ∃ y : AdditiveClassGroup, nsmulAddMonoidHom 2 y = 2 • x
    exact ⟨x, rfl⟩)

/-- The projection from the ideal class group onto its quotient modulo squares. -/
noncomputable def projectClass : AdditiveClassGroup →+ ClassGroupModTwo :=
  QuotientAddGroup.mk' classDoubles

private noncomputable def classAt46 (i : Fin 46) : ClassGroup (𝓞 CubicField) :=
  smallPrimeClassAt (Fin.cast smallPrimeLabels_length.symm i)

private noncomputable def classGenerator (i : Fin 46) : ClassGroupModTwo :=
  projectClass (Additive.ofMul (classAt46 i))

private noncomputable def classGeneratorMap : (Fin 46 → ZMod 2) →ₗ[ZMod 2] ClassGroupModTwo :=
  (Pi.basisFun (ZMod 2) (Fin 46)).constr (ZMod 2) classGenerator

private theorem classGeneratorMap_basis (i : Fin 46) :
    classGeneratorMap (Pi.basisFun (ZMod 2) (Fin 46) i) = classGenerator i := by
  exact (Pi.basisFun (ZMod 2) (Fin 46)).constr_basis (ZMod 2) classGenerator i

private noncomputable def factorVector {ι : Type*} [Fintype ι]
    (index : ι → Fin 46) (exponent : ι → ℕ) : Fin 46 → ZMod 2 :=
  ∑ j, (exponent j : ZMod 2) • (Pi.basisFun (ZMod 2) (Fin 46) (index j))

private theorem classGeneratorMap_factorVector {ι : Type*} [Fintype ι]
    (index : ι → Fin 46) (exponent : ι → ℕ) :
    classGeneratorMap (factorVector index exponent) =
      projectClass (Additive.ofMul (∏ j, classAt46 (index j) ^ exponent j)) := by
  simp only [factorVector, map_sum, classGeneratorMap_basis, classGenerator,
    ofMul_prod, ofMul_pow, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem factorVector_eq_exponent (fs : List (ℕ × ℕ)) (index : Fin fs.length → Fin 46)
    (hIndex : ∀ i, (index i).val = (fs.get i).1) :
    factorVector index (fun i => (fs.get i).2) = fun j => factorExponentModTwo fs j.val := by
  ext j
  let term (f : ℕ × ℕ) : ℕ := if f.1 = j.val then f.2 else 0
  have hList : (fs.map term).sum = ∑ i : Fin fs.length, term (fs.get i) := by
    rw [← List.sum_ofFn]
    congr 1
    calc
      List.map term fs = List.map term (List.ofFn (fun i : Fin fs.length => fs[i.val])) :=
        congrArg (List.map term) List.ofFn_getElem.symm
      _ = _ := by rw [List.map_ofFn]; rfl
  change (factorVector index fun i => (fs.get i).2) j = ((fs.map term).sum : ℕ)
  rw [hList, Nat.cast_sum]
  simp only [factorVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : index i = j
  · have ht : (fs.get i).1 = j.val := (hIndex i).symm.trans (congrArg Fin.val h)
    simp only [List.get_eq_getElem] at ht
    simp [h, term, ht]
  · have ht : (fs.get i).1 ≠ j.val := fun e => h (Fin.ext ((hIndex i).trans e))
    simp only [List.get_eq_getElem] at ht
    simp [Ne.symm h, term, ht]

private theorem rationalRow_in_kernel (i : RationalRelationIndex) :
    classRelationMatrix (rationalRelationRow i) ∈ classGeneratorMap.ker := by
  let r := rationalPrimeRelations.get i
  let k (j : RationalFactorIndex i) := Fin.cast smallPrimeLabels_length (rationalFactorLabelIndex i j)
  have hVec : factorVector k (rationalFactorExponent i) = classRelationMatrix (rationalRelationRow i) := by
    calc
      _ = fun j => factorExponentModTwo r.factorPowers j.val := factorVector_eq_exponent _ k (fun _ => rfl)
      _ = _ := funext fun j => (rationalRelationRow_correct i j).symm
  rw [LinearMap.mem_ker, ← hVec, classGeneratorMap_factorVector]
  have hProd : ∏ j, classAt46 (k j) ^ rationalFactorExponent i j = 1 :=
    rationalPrimeRelation_classProduct_eq_one i
  rw [hProd, ofMul_one, map_zero]

private theorem principalRow_in_kernel (i : Fin relationNormWitnesses.length) :
    classRelationMatrix (principalRelationRow i) ∈ classGeneratorMap.ker := by
  let r := relationNormWitnesses.get i
  let k (j : RelationFactorIndex i) := Fin.cast smallPrimeLabels_length (relationFactorLabelIndex i j)
  let e (j : RelationFactorIndex i) := (r.factorPowers.get j).2
  have hVec : factorVector k e = classRelationMatrix (principalRelationRow i) := by
    calc
      _ = fun j => factorExponentModTwo r.factorPowers j.val := factorVector_eq_exponent _ k (fun _ => rfl)
      _ = _ := funext fun j => (principalRelationRow_correct i j).symm
  rw [LinearMap.mem_ker, ← hVec, classGeneratorMap_factorVector]
  have hProd : ∏ j, classAt46 (k j) ^ e j = 1 := relationWitness_classProduct_eq_one i
  rw [hProd, ofMul_one, map_zero]

private theorem relationMatrix_in_kernel (i : Fin 44) : classRelationMatrix i ∈ classGeneratorMap.ker := by
  by_cases h : i.val < 13
  · let k : RationalRelationIndex := ⟨i.val, lt_of_lt_of_eq h rationalPrimeRelations_length.symm⟩
    have hi : rationalRelationRow k = i := Fin.ext rfl
    simpa only [hi] using rationalRow_in_kernel k
  · have hi := i.isLt
    let k : Fin relationNormWitnesses.length :=
      ⟨i.val - 13, lt_of_lt_of_eq (show i.val - 13 < 31 by omega) relationNormWitnesses_length.symm⟩
    have hk : principalRelationRow k = i := Fin.ext (show 13 + (i.val - 13) = i.val by omega)
    simpa only [hk] using principalRow_in_kernel k

private theorem classGeneratorMap_surjective : Function.Surjective classGeneratorMap := by
  let H : Subgroup (ClassGroup (𝓞 CubicField)) :=
    { carrier := {a | projectClass (Additive.ofMul a) ∈ classGeneratorMap.range}
      one_mem' := by
        change projectClass (Additive.ofMul 1) ∈ classGeneratorMap.range
        rw [ofMul_one, map_zero]
        exact classGeneratorMap.range.zero_mem
      mul_mem' := by
        intro a b ha hb
        change projectClass (Additive.ofMul (a * b)) ∈ classGeneratorMap.range
        rw [ofMul_mul, map_add]
        exact classGeneratorMap.range.add_mem ha hb
      inv_mem' := by
        intro a ha
        change projectClass (Additive.ofMul a⁻¹) ∈ classGeneratorMap.range
        rw [ofMul_inv, map_neg]
        exact classGeneratorMap.range.neg_mem ha }
  have hIncl : Set.range smallPrimeClassAt ⊆ H := by
    rintro _ ⟨i, rfl⟩
    let j := Fin.cast smallPrimeLabels_length i
    change projectClass (Additive.ofMul (smallPrimeClassAt i)) ∈ classGeneratorMap.range
    refine ⟨Pi.basisFun (ZMod 2) (Fin 46) j, ?_⟩
    rw [classGeneratorMap_basis]
    rfl
  have hTop : H = ⊤ := by
    apply top_unique
    rw [← smallPrimeClassAt_generate]
    exact (Subgroup.closure_le (k := Set.range smallPrimeClassAt) (K := H)).mpr hIncl
  intro a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective classDoubles a
  have hMem : b.toMul ∈ H := by rw [hTop]; exact Subgroup.mem_top _
  exact hMem

/-- The two-rank of the ideal class group is at most two. -/
theorem classGroupModTwo_finrank_le_two : Module.finrank (ZMod 2) ClassGroupModTwo ≤ 2 := by
  let row (i : Fin 44) : classGeneratorMap.ker := ⟨classRelationMatrix i, relationMatrix_in_kernel i⟩
  have hLI : LinearIndependent (ZMod 2) row :=
    LinearIndependent.of_comp classGeneratorMap.ker.subtype classRelationRows_independent
  have hDim : 44 ≤ Module.finrank (ZMod 2) classGeneratorMap.ker := by
    simpa only [Fintype.card_fin] using hLI.fintype_card_le_finrank
  have hRank := classGeneratorMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr classGeneratorMap_surjective, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hRank
  omega

theorem classGroupModTwo_card_le_four : Nat.card ClassGroupModTwo ≤ 4 := by
  have : Module.Finite (ZMod 2) ClassGroupModTwo :=
    Module.Finite.of_surjective classGeneratorMap classGeneratorMap_surjective
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide) classGroupModTwo_finrank_le_two

/-- The class group has at most four elements killed by doubling. -/
theorem classGroup_two_torsion_card_le_four :
    Nat.card {a : AdditiveClassGroup // 2 • a = 0} ≤ 4 := by
  let d : AdditiveClassGroup →+ AdditiveClassGroup := nsmulAddMonoidHom 2
  have hRange : Nat.card (AdditiveClassGroup ⧸ d.ker) = Nat.card d.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange d).toEquiv
  have hKer := d.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [hRange] at hKer
  have hImage := d.range.card_eq_card_quotient_mul_card_addSubgroup
  have hCompare : Nat.card d.range * Nat.card d.ker =
      Nat.card d.range * Nat.card ClassGroupModTwo := hKer.symm.trans (by
    rw [Nat.mul_comm]
    exact hImage)
  have hEq := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := d.range)) hCompare
  change Nat.card d.ker ≤ 4
  rw [hEq]
  exact classGroupModTwo_card_le_four

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.classGroupModTwo_finrank_le_two
#print axioms LeftToSolve.BSD.Curve234446.classGroup_two_torsion_card_le_four
