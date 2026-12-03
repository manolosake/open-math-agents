-- SPDX-License-Identifier: Apache-2.0
import ClassGroupPrimeTable234446

/-!
# Principal relation norms for the 234446.a1 descent field

The witnesses give explicit elements in the integral power basis. The
arithmetic checks bind their field norms and proposed prime powers to
the table of prime ideals. The factorization of their principal ideals
requires the additional local divisibility argument.
-/

namespace LeftToSolve.BSD.Curve234446

open NumberField
open scoped NumberField

/-- Coefficients in the integral power basis, a signed norm and table-indexed powers. -/
structure RelationNormWitness where
  constant : ℤ
  linear : ℤ
  quadratic : ℤ
  signedNorm : ℤ
  factorPowers : List (ℕ × ℕ)

/-- The 31 non-rational elements used for principal ideal relations. -/
def relationNormWitnesses : List RelationNormWitness :=
  [⟨0, 1, 0, -170, [(0, 1), (3, 1), (8, 1)]⟩,
   ⟨1, -1, -1, -34751, [(11, 1), (16, 1), (24, 1)]⟩,
   ⟨1, -1, 0, 106, [(1, 1), (19, 1)]⟩,
   ⟨1, 0, -1, -24592, [(1, 4), (15, 1), (19, 1)]⟩,
   ⟨0, 2, -1, -7820, [(0, 2), (3, 1), (8, 1), (12, 1)]⟩,
   ⟨0, 2, 1, 48620, [(0, 2), (3, 1), (5, 1), (7, 1), (8, 1)]⟩,
   ⟨1, -2, 2, 160121, [(7, 1), (32, 1), (35, 1)]⟩,
   ⟨1, 0, 2, 249203, [(10, 1), (31, 1), (37, 1)]⟩,
   ⟨1, 2, -1, -4658, [(1, 1), (10, 1), (36, 1)]⟩,
   ⟨2, -1, 2, 222122, [(0, 1), (9, 1), (18, 1), (39, 1)]⟩,
   ⟨2, 0, -1, -20536, [(0, 3), (9, 1), (44, 1)]⟩,
   ⟨2, 2, -1, -1744, [(0, 4), (34, 1)]⟩,
   ⟨2, 2, 1, 59296, [(0, 5), (10, 1), (33, 1)]⟩,
   ⟨1, -3, 0, 4012, [(1, 2), (9, 1), (23, 1)]⟩,
   ⟨1, 2, -3, -547172, [(1, 2), (14, 1), (19, 1), (28, 1)]⟩,
   ⟨1, 3, -2, -87932, [(1, 2), (7, 1), (11, 1), (27, 1)]⟩,
   ⟨2, -3, 0, 3434, [(0, 1), (10, 1), (30, 1)]⟩,
   ⟨2, -3, 2, 132182, [(0, 1), (14, 1), (17, 1), (20, 1)]⟩,
   ⟨2, -2, -3, -889600, [(0, 8), (4, 1), (40, 1)]⟩,
   ⟨2, 2, -3, -511328, [(0, 5), (11, 1), (13, 2)]⟩,
   ⟨2, 3, 2, 394850, [(0, 1), (4, 1), (21, 1), (42, 1)]⟩,
   ⟨3, -1, -1, -26129, [(10, 1), (14, 1), (21, 1)]⟩,
   ⟨3, 0, 2, 286781, [(5, 1), (14, 2), (16, 1)]⟩,
   ⟨3, 1, -1, -7367, [(20, 1), (41, 1)]⟩,
   ⟨3, 2, -2, -99325, [(4, 1), (13, 1), (38, 1)]⟩,
   ⟨3, 3, -1, 7139, [(6, 1), (22, 1)]⟩,
   ⟨1, -4, -1, -53756, [(1, 2), (29, 1), (43, 1)]⟩,
   ⟨1, -1, 4, 1744654, [(1, 1), (21, 1), (34, 1), (45, 1)]⟩,
   ⟨1, 4, -3, -358174, [(1, 1), (16, 1), (20, 1), (33, 1)]⟩,
   ⟨4, -2, 1, 23068, [(0, 2), (25, 1), (26, 1)]⟩,
   ⟨3, -5, 0, 16432, [(1, 4), (7, 1), (26, 1)]⟩]

theorem relationNormWitnesses_length : relationNormWitnesses.length = 31 := rfl

/-- The element given by the witness coordinates. -/
noncomputable def RelationNormWitness.element (w : RelationNormWitness) : 𝓞 CubicField :=
  reducedCombination w.constant w.linear w.quadratic

private def recordedFactorNorm (f : ℕ × ℕ) : ℕ :=
  (((smallPrimeLabels[f.1]?).map SmallPrimeLabel.idealNorm).getD 0) ^ f.2

set_option maxRecDepth 100000 in
private theorem recordedNorms_checked :
    ∀ i : Fin relationNormWitnesses.length,
      let w := relationNormWitnesses.get i
      reducedCombinationNorm w.constant w.linear w.quadratic = w.signedNorm ∧
        w.signedNorm ≠ 0 ∧
        w.signedNorm.natAbs = (w.factorPowers.map recordedFactorNorm).prod := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem factorIndices_checked :
    ∀ i : Fin relationNormWitnesses.length,
      (relationNormWitnesses.get i).factorPowers.all
        (fun f => f.1 < smallPrimeLabels.length && 0 < f.2) = true := by
  decide +kernel

/-- The field norm equals the signed value determined by the finite certificate. -/
theorem relationWitness_fieldNorm (i : Fin relationNormWitnesses.length) :
    let w := relationNormWitnesses.get i
    Algebra.norm ℤ w.element = w.signedNorm := by
  dsimp only [RelationNormWitness.element]
  rw [reducedCombination_norm_eq]
  exact (recordedNorms_checked i).1

theorem relationWitness_fieldNorm_ne_zero (i : Fin relationNormWitnesses.length) :
    Algebra.norm ℤ (relationNormWitnesses.get i).element ≠ 0 := by
  rw [relationWitness_fieldNorm]
  exact (recordedNorms_checked i).2.1

theorem relationWitness_indices (i : Fin relationNormWitnesses.length)
    (f : ℕ × ℕ) (hf : f ∈ (relationNormWitnesses.get i).factorPowers) :
    f.1 < smallPrimeLabels.length ∧ 0 < f.2 := by
  have h := List.all_eq_true.mp (factorIndices_checked i) f hf
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h

/-- The indices of the factor entries of one principal relation. -/
abbrev RelationFactorIndex (i : Fin relationNormWitnesses.length) :=
  Fin (relationNormWitnesses.get i).factorPowers.length

/-- The table index corresponding to an entry of one principal relation. -/
def relationFactorLabelIndex (i : Fin relationNormWitnesses.length) (j : RelationFactorIndex i) :
    Fin smallPrimeLabels.length :=
  let f := (relationNormWitnesses.get i).factorPowers.get j
  ⟨f.1, (relationWitness_indices i f (List.get_mem _ j)).1⟩

private noncomputable def actualFactorNorm (i : Fin relationNormWitnesses.length)
    (f : {f // f ∈ (relationNormWitnesses.get i).factorPowers}) : ℕ :=
  (smallPrimeIdealAt ⟨f.val.1, (relationWitness_indices i f.val f.property).1⟩).val.absNorm ^ f.val.2

private theorem actualFactorNorm_eq (i : Fin relationNormWitnesses.length)
    (f : {f // f ∈ (relationNormWitnesses.get i).factorPowers}) :
    actualFactorNorm i f = recordedFactorNorm f.val := by
  unfold actualFactorNorm recordedFactorNorm
  rw [smallPrimeIdealAt_absNorm, List.getElem?_eq_getElem (relationWitness_indices i f.val f.property).1]
  rfl

/-- The product of the actual prime ideal norms equals the absolute field norm. -/
theorem relationWitness_absNorm_product (i : Fin relationNormWitnesses.length) :
    let w := relationNormWitnesses.get i
    (Algebra.norm ℤ w.element).natAbs = (w.factorPowers.attach.map (actualFactorNorm i)).prod := by
  have hMap := List.map_congr_left (l := (relationNormWitnesses.get i).factorPowers.attach)
    (fun f _ => actualFactorNorm_eq i f)
  dsimp only
  rw [relationWitness_fieldNorm, hMap, List.attach_map_val]
  exact (recordedNorms_checked i).2.2

/-- The absolute field norm is the product of the prime ideal norms with their recorded powers. -/
theorem relationWitness_absNorm_finprod (i : Fin relationNormWitnesses.length) :
    let w := relationNormWitnesses.get i
    (Algebra.norm ℤ w.element).natAbs =
      ∏ j : RelationFactorIndex i,
        (smallPrimeIdealAt (relationFactorLabelIndex i j)).val.absNorm ^ (w.factorPowers.get j).2 := by
  let w := relationNormWitnesses.get i
  let n (j : RelationFactorIndex i) :=
    (smallPrimeIdealAt (relationFactorLabelIndex i j)).val.absNorm ^ (w.factorPowers.get j).2
  have h : w.factorPowers.attach.map (actualFactorNorm i) = List.ofFn n := by
    apply List.ext_getElem
    · simp [w]
    · intro j hj₁ hj₂
      simp only [List.getElem_map, List.getElem_attach, List.getElem_ofFn]
      rfl
  change (Algebra.norm ℤ w.element).natAbs = ∏ j, n j
  rw [relationWitness_absNorm_product i, h, List.prod_ofFn]

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.relationWitness_fieldNorm
#print axioms LeftToSolve.BSD.Curve234446.relationWitness_absNorm_product
#print axioms LeftToSolve.BSD.Curve234446.relationWitness_absNorm_finprod
