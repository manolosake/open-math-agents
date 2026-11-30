import research.erdos1052.FiveOddFourHigh1459Profile

/-! Bound the gain from including two more binary indices in the 29179 root rectangle. -/

namespace Erdos1052.ForcedCore

private def lastRootRows : Finset ℕ := {27, 28}

private def lastRootProduct : ℚ :=
  ∏ i∈lastRootRows, ∏ j∈Finset.range 13, directedRootFactorAt 57600000 [] i j

private theorem last_root_entry_le (rows : List ParentWeight) (keep : ℕ → Bool) {i : ℕ}
    (member : i∈lastRootRows) (j : ℕ) :
    directedRootFilteredFactorAt 57600000 keep rows i j ≤ directedRootFactorAt 57600000 [] i j := by
  have lowerIndex : 27 ≤ i := by
    simp only [lastRootRows, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl <;> decide
  have lowerPower : (2:ℕ)^27≤2^i := Nat.pow_le_pow_right (by decide) lowerIndex
  have lowerProduct : (2:ℕ)^i≤2^i*5^j := Nat.le_mul_of_pos_right _ (by positivity)
  have outside : ¬2^i*5^j-1≤57600000 := by
    have lower := lowerPower.trans lowerProduct
    omega
  have same : directedRootFactorAt 57600000 rows i j = directedRootFactorAt 57600000 [] i j := by
    simp only [directedRootFactorAt, if_neg outside]
  unfold directedRootFilteredFactorAt
  rw [same]
  split
  · exact le_rfl
  · exact directed_root_filtered_factor_at_one (by decide : 2≤57600000)
      (directed_profile_ranges
        (by decide : directedProfileOK (∅ : Finset ℕ) (fun _ _ => false) [] = true))
      (fun _ => true) i j

private theorem extra_root_rows_bound {special : Finset ℕ} {edge : ℕ → ℕ → Bool}
    {rows : List ParentWeight} (checked : directedProfileOK special edge rows = true)
    (keep : ℕ → Bool) :
    directedRootRectangleSizedAt 28 13 57600000 keep rows ≤
      directedRootRectangleSizedAt 26 13 57600000 keep rows * lastRootProduct := by
  have partition : Finset.Icc 1 28 = (Finset.Icc 1 26 : Finset ℕ) ∪ lastRootRows := by decide +kernel
  have separated : Disjoint (Finset.Icc 1 26 : Finset ℕ) lastRootRows := by decide
  unfold directedRootRectangleSizedAt
  rw [partition, Finset.prod_union separated]
  have one (i j : ℕ) : 1≤directedRootFilteredFactorAt 57600000 keep rows i j :=
    directed_root_filtered_factor_at_one (by decide : 2≤57600000) (directed_profile_ranges checked) keep i j
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ =>
    Finset.prod_nonneg fun j _ => zero_le_one.trans (one i j))
  apply Finset.prod_le_prod
  · intro i _
    exact Finset.prod_nonneg (fun j _ => zero_le_one.trans (one i j))
  · intro i mem
    exact Finset.prod_le_prod (fun j _ => zero_le_one.trans (one i j))
      (fun j _ => last_root_entry_le rows keep mem j)

set_option maxRecDepth 16000 in
private theorem extra_root_rows_with_tail :
    lastRootProduct * directedRootTailFactor 28 13 ≤
      directedRootTailFactor 26 13 * (999999975/1000000000 : ℚ) := by
  decide +kernel

theorem directed_root_29179_tail_with_two_more_rows {special : Finset ℕ} {edge : ℕ → ℕ → Bool}
    {rows : List ParentWeight} (checked : directedProfileOK special edge rows = true)
    (keep : ℕ → Bool) :
    directedRootRectangleSizedAt 28 13 57600000 keep rows * directedRootTailFactor 28 13 ≤
      directedRootRectangleSizedAt 26 13 57600000 keep rows *
        directedRootTailFactor 26 13 * (999999975/1000000000 : ℚ) := by
  have rectangleNonneg : 0≤directedRootRectangleSizedAt 26 13 57600000 keep rows := by
    unfold directedRootRectangleSizedAt
    apply Finset.prod_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro j _
    exact zero_le_one.trans (directed_root_filtered_factor_at_one (by decide : 2≤57600000)
      (directed_profile_ranges checked) keep i j)
  calc
    _ ≤ (directedRootRectangleSizedAt 26 13 57600000 keep rows * lastRootProduct) *
        directedRootTailFactor 28 13 :=
      mul_le_mul_of_nonneg_right (extra_root_rows_bound checked keep) (by decide +kernel)
    _ = directedRootRectangleSizedAt 26 13 57600000 keep rows *
        (lastRootProduct * directedRootTailFactor 28 13) := mul_assoc _ _ _
    _ ≤ directedRootRectangleSizedAt 26 13 57600000 keep rows *
        (directedRootTailFactor 26 13 * (999999975/1000000000 : ℚ)) :=
      mul_le_mul_of_nonneg_left extra_root_rows_with_tail rectangleNonneg
    _ = _ := (mul_assoc _ _ _).symm

end Erdos1052.ForcedCore
