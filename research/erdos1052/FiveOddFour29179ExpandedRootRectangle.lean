import research.erdos1052.FiveOddFour29179RootTail

/-! A checked 32-by-14 extension of the 29179 root rectangle. -/

namespace Erdos1052.ForcedCore

private def extensionRoot (v : ℕ × ℕ) : ℕ := 2^v.1*5^v.2-1

private def oldRectangle : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 26).product (Finset.range 13)

private def largerRectangle : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 32).product (Finset.range 14)

private def addedIndices : Finset (ℕ × ℕ) := largerRectangle \ oldRectangle

private def extensionWitnesses : Finset (ℕ × ℕ × ℕ) :=
  {(6,13,13709), (8,13,11), (10,13,929), (12,13,491), (14,13,61), (16,13,207869), (18,13,11), (22,13,29),
   (24,13,47869), (26,13,19), (27,0,7), (27,2,281), (27,4,359), (27,6,7), (27,10,407157943), (27,12,7),
   (28,1,17989), (28,3,11), (28,5,19), (28,7,79), (28,9,71), (28,13,11), (29,0,233), (29,2,17), (29,4,7),
   (29,8,23), (29,10,7), (29,12,113), (30,1,479), (30,3,31), (30,5,11), (30,9,31), (30,11,8001859),
   (30,13,18251), (31,2,7), (31,4,23), (31,6,17), (31,8,7), (31,12,127), (32,3,109), (32,5,269), (32,7,11),
   (32,9,25590431), (32,13,541)}

def oddFour29179ExtendedRootComposites : Finset ℕ :=
  extensionWitnesses.image (fun w => extensionRoot (w.1, w.2.1))

private theorem extension_witnesses_checked : ∀ w∈extensionWitnesses,
    1<w.2.2 ∧ w.2.2<extensionRoot (w.1,w.2.1) ∧ w.2.2∣extensionRoot (w.1,w.2.1) := by
  decide +kernel

theorem odd_four_29179_extended_root_composites_absent {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2) :
    ∀ p∈oddFour29179ExtendedRootComposites, p∉P := by
  intro p member present
  obtain ⟨w, witness, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨one, smaller, divides⟩ := extension_witnesses_checked w witness
  rcases (Nat.dvd_prime (prime _ present).1).mp divides with equal | equal <;> omega

private def extensionFactor (v : ℕ × ℕ) : ℚ :=
  directedRootFilteredFactorAt 57600000 (fun p => decide (p∉oddFour29179ExtendedRootComposites))
    [] v.1 v.2

private def extensionProduct : ℚ := ∏ v∈addedIndices, extensionFactor v

private theorem extension_outside {v : ℕ × ℕ} (mem : v∈addedIndices) : 57600000<extensionRoot v := by
  rcases v with ⟨i,j⟩
  obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp mem
  have positive : 0 < i := by
    have h := Finset.mem_Icc.mp (Finset.mem_product.mp inside).1
    omega
  by_cases highI : 26 < i
  · have lower : (2:ℕ)^27≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have growing : (2:ℕ)^i≤2^i*5^j := Nat.le_mul_of_pos_right _ (by positivity)
    have result := lower.trans growing
    change 57600000<2^i*5^j-1
    omega
  · have highJ : 13≤j := by
      by_contra lowJ
      apply outside
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_range.mpr (by omega)⟩
    have lower : (5:ℕ)^13≤5^j := Nat.pow_le_pow_right (by decide) highJ
    have growing : (5:ℕ)^j≤2^i*5^j := Nat.le_mul_of_pos_left _ (by positivity)
    have result := lower.trans growing
    change 57600000<2^i*5^j-1
    omega

private theorem extension_entry_le {rows : List ParentWeight} (keep : ℕ → Bool)
    (skip : ∀ p∈oddFour29179ExtendedRootComposites, keep p=false) {v : ℕ × ℕ} (hv : v∈addedIndices) :
    directedRootFilteredFactorAt 57600000 keep rows v.1 v.2≤extensionFactor v := by
  by_cases composite : extensionRoot v∈oddFour29179ExtendedRootComposites
  · have hidden := skip _ composite
    change (if keep (extensionRoot v) then directedRootFactorAt 57600000 rows v.1 v.2 else 1)≤
      if decide (extensionRoot v∉oddFour29179ExtendedRootComposites) then directedRootFactorAt 57600000 [] v.1 v.2 else 1
    simp [hidden, composite]
  · have beyond := not_le_of_gt (extension_outside hv)
    have same : directedRootFactorAt 57600000 rows v.1 v.2 = directedRootFactorAt 57600000 [] v.1 v.2 := by
      change ¬2^v.1*5^v.2-1≤57600000 at beyond
      simp only [directedRootFactorAt, if_neg beyond]
    change (if keep (extensionRoot v) then directedRootFactorAt 57600000 rows v.1 v.2 else 1)≤
      if decide (extensionRoot v∉oddFour29179ExtendedRootComposites) then directedRootFactorAt 57600000 [] v.1 v.2 else 1
    simp only [same, composite, not_false_eq_true, decide_true, if_true]
    split
    · exact le_rfl
    · exact directed_root_filtered_factor_at_one (by decide : 2≤57600000)
        (directed_profile_ranges
          (by decide : directedProfileOK (∅ : Finset ℕ) (fun _ _ => false) [] = true))
        (fun _ => true) v.1 v.2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem odd_four_29179_extension_ratio :
    extensionProduct * directedRootTailFactor 32 14 ≤
      directedRootTailFactor 26 13 * (999999963/1000000000 : ℚ) := by
  decide +kernel

theorem directed_root_29179_larger_rectangle {special : Finset ℕ} {edge : ℕ → ℕ → Bool}
    {rows : List ParentWeight} (checked : directedProfileOK special edge rows = true)
    (keep : ℕ → Bool) (skip : ∀ p∈oddFour29179ExtendedRootComposites, keep p=false) :
    directedRootRectangleSizedAt 32 14 57600000 keep rows * directedRootTailFactor 32 14 ≤
      directedRootRectangleSizedAt 26 13 57600000 keep rows *
        directedRootTailFactor 26 13 * (999999963/1000000000 : ℚ) := by
  let factor (v : ℕ × ℕ) := directedRootFilteredFactorAt 57600000 keep rows v.1 v.2
  have subset : oldRectangle⊆largerRectangle := by decide +kernel
  have partition : (∏ v∈addedIndices, factor v)*(∏ v∈oldRectangle, factor v) =
      ∏ v∈largerRectangle, factor v := Finset.prod_sdiff subset
  have split : directedRootRectangleSizedAt 32 14 57600000 keep rows =
      directedRootRectangleSizedAt 26 13 57600000 keep rows*(∏ v∈addedIndices, factor v) := by
    change (∏ i∈Finset.Icc 1 32, ∏ j∈Finset.range 14, factor (i,j)) =
      (∏ i∈Finset.Icc 1 26, ∏ j∈Finset.range 13, factor (i,j))*(∏ v∈addedIndices, factor v)
    rw [← Finset.prod_product, ← Finset.prod_product]
    exact partition.symm.trans (mul_comm _ _)
  have nonnegative (v : ℕ × ℕ) : 0≤factor v :=
    zero_le_one.trans (directed_root_filtered_factor_at_one (by decide : 2≤57600000)
      (directed_profile_ranges checked) keep v.1 v.2)
  have oldNonnegative : 0≤directedRootRectangleSizedAt 26 13 57600000 keep rows := by
    unfold directedRootRectangleSizedAt
    exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => nonnegative (i,j)
  have extra : (∏ v∈addedIndices, factor v)≤extensionProduct :=
    Finset.prod_le_prod (fun v _ => nonnegative v) (fun _ h => extension_entry_le keep skip h)
  rw [split]
  calc
    _ ≤ (directedRootRectangleSizedAt 26 13 57600000 keep rows * extensionProduct) *
        directedRootTailFactor 32 14 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left extra oldNonnegative) (by decide +kernel)
    _ = directedRootRectangleSizedAt 26 13 57600000 keep rows *
        (extensionProduct * directedRootTailFactor 32 14) := mul_assoc _ _ _
    _ ≤ directedRootRectangleSizedAt 26 13 57600000 keep rows *
        (directedRootTailFactor 26 13 * (999999963/1000000000 : ℚ)) :=
      mul_le_mul_of_nonneg_left odd_four_29179_extension_ratio oldNonnegative
    _ = _ := (mul_assoc _ _ _).symm

end Erdos1052.ForcedCore
