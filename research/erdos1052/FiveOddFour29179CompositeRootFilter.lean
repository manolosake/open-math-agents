import research.erdos1052.FiveOddFourDeepChainAt29179RootCharge

/-! Proper divisors for composite entries above the root rectangle's primality cutoff. -/

namespace Erdos1052.ForcedCore.CompositeRootsAt29179

private def root (v : ℕ × ℕ) : ℕ := 2^v.1*5^v.2-1

private def witnesses : Finset (ℕ × ℕ × ℕ) :=
  {(10,7,1709), (24,1,181), (6,9,499), (13,6,7937), (2,11,4831), (9,8,89), (16,5,571),
   (19,4,113), (1,12,113), (8,9,691), (22,3,19919), (18,5,6571), (7,10,4409), (21,4,89),
   (17,6,311), (16,7,59), (12,9,1999), (26,3,251), (15,8,14407), (22,5,151), (18,7,1361),
   (7,12,47), (17,8,73), (24,5,1609), (16,9,359), (12,11,251), (15,10,199), (11,12,2969),
   (14,11,131), (21,8,71), (13,12,3833), (23,8,103), (26,7,61), (18,11,211), (17,12,127),
   (20,11,139), (19,12,89)}

def indices : Finset (ℕ × ℕ) := witnesses.image fun w => (w.1, w.2.1)

def excluded : Finset ℕ := indices.image root

private theorem witnesses_valid : ∀ w∈witnesses,
    (w.1,w.2.1)∈rectangle29179 ∧ 57600000<root (w.1,w.2.1) ∧ Odd (w.1+w.2.1) ∧
      permittedParent 1 ∅ (root (w.1,w.2.1))=true ∧
      1<w.2.2 ∧ w.2.2<root (w.1,w.2.1) ∧ w.2.2∣root (w.1,w.2.1) := by
  decide +kernel

theorem indices_card : indices.card = 37 := by
  decide +kernel

theorem indices_subset : indices ⊆ rectangle29179 := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact (witnesses_valid _ hw).1

theorem absent {P : Finset ℕ} (prime : ∀ p∈P,p.Prime ∧ p≠2) :
    ∀ p∈excluded, p∉P := by
  intro p hp present
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨_, _, _, _, one, smaller, divides⟩ := witnesses_valid _ hw
  exact ((Nat.dvd_prime (prime _ present).1).mp divides).elim (by omega) (by omega)

def unfilteredProduct : ℚ := ∏ v∈indices, terminalFactor (root v)

theorem unfiltered_product (rows : List ParentWeight) :
    (∏ v∈indices, directedRootFilteredFactorAt 57600000 keepWithout131071 rows v.1 v.2) =
      unfilteredProduct := by
  apply Finset.prod_congr rfl
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨_, large, parity, permitted, _, _, _⟩ := witnesses_valid _ hw
  have keep : keepWithout131071 (root (w.1,w.2.1)) = true := by
    simp [oddFourHigh1459KeepAt, not_le_of_gt large]
  change directedRootFilteredFactorAt 57600000 keepWithout131071 rows w.1 w.2.1 =
    terminalFactor (root (w.1,w.2.1))
  dsimp only [root] at large permitted keep ⊢
  simp only [directedRootFilteredFactorAt, directedRootFactorAt, keep, if_true,
    if_pos parity, if_neg (not_le_of_gt large), permitted]

theorem filtered_product (other : Finset ℕ) (rows : List ParentWeight) :
    (∏ v∈indices, directedRootFilteredFactorAt 57600000 (highRootFilter (other ∪ excluded)) rows v.1 v.2) = 1 := by
  apply Finset.prod_eq_one
  intro v hv
  have mem : root v ∈ other ∪ excluded :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem root hv)
  have removed : highRootFilter (other ∪ excluded) (root v) = false := by
    simp [highRootFilter, mem]
  dsimp only [root] at removed
  simp only [directedRootFilteredFactorAt, removed, Bool.false_eq_true, if_false]

theorem unfiltered_product_pos : 0 < unfilteredProduct := by
  decide +kernel

theorem reciprocal_bound : 1 / unfilteredProduct ≤ (999999864 / 1000000000 : ℚ) := by
  decide +kernel


set_option maxRecDepth 16000 in
private theorem root_is_excluded_iff (v : ℕ × ℕ) (mem : v∈rectangle29179) :
    root v∈excluded ↔ v∈indices := by
  exact (by decide +kernel : ∀ u∈rectangle29179, root u∈excluded ↔ u∈indices) v mem

/-- If the other exclusions leave these entries intact, filtering them removes their whole factor. -/
theorem rectangle_divided_by_composite_product (other : Finset ℕ) (rows : List ParentWeight)
    (disjoint : Disjoint other excluded) :
    directedRootRectangleSizedAt 26 13 57600000 (highRootFilter (other ∪ excluded)) rows =
      directedRootRectangleSizedAt 26 13 57600000 (highRootFilter other) rows / unfilteredProduct := by
  let old (v : ℕ × ℕ) :=
    directedRootFilteredFactorAt 57600000 (highRootFilter other) rows v.1 v.2
  let new (v : ℕ × ℕ) :=
    directedRootFilteredFactorAt 57600000 (highRootFilter (other ∪ excluded)) rows v.1 v.2
  let common (v : ℕ × ℕ) :=
    directedRootFilteredFactorAt 57600000 keepWithout131071 rows v.1 v.2
  have newSame : (∏ v∈rectangle29179 \ indices, new v) = ∏ v∈rectangle29179 \ indices, old v := by
    apply Finset.prod_congr rfl
    intro v mem
    obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp mem
    have notExcluded : root v∉excluded := fun h => outside ((root_is_excluded_iff v inside).mp h)
    change (if highRootFilter (other ∪ excluded) (root v) then directedRootFactorAt 57600000 rows v.1 v.2 else 1) =
      if highRootFilter other (root v) then directedRootFactorAt 57600000 rows v.1 v.2 else 1
    simp only [highRootFilter, Finset.mem_union, notExcluded, or_false]
  have oldProduct : (∏ v∈indices, old v) = unfilteredProduct := by
    calc
      _ = ∏ v∈indices, common v := by
        apply Finset.prod_congr rfl
        intro v mem
        have member : root v∈excluded := Finset.mem_image_of_mem root mem
        have different : root v∉other := fun h => Finset.disjoint_left.mp disjoint h member
        change (if highRootFilter other (root v) then directedRootFactorAt 57600000 rows v.1 v.2 else 1) =
          if keepWithout131071 (root v) then directedRootFactorAt 57600000 rows v.1 v.2 else 1
        simp [highRootFilter, different]
      _ = unfilteredProduct := unfiltered_product rows
  have newProduct : (∏ v∈indices, new v) = 1 := filtered_product other rows
  have oldSplit : (∏ v∈rectangle29179 \ indices, old v)*(∏ v∈indices, old v) = ∏ v∈rectangle29179, old v :=
    Finset.prod_sdiff indices_subset
  have newSplit : (∏ v∈rectangle29179 \ indices, new v)*(∏ v∈indices, new v) = ∏ v∈rectangle29179, new v :=
    Finset.prod_sdiff indices_subset
  change (∏ i∈Finset.Icc 1 26, ∏ j∈Finset.range 13, new (i,j)) =
    (∏ i∈Finset.Icc 1 26, ∏ j∈Finset.range 13, old (i,j)) / unfilteredProduct
  rw [←Finset.prod_product, ←Finset.prod_product, ←newSplit, ←oldSplit, newSame, newProduct,
    oldProduct, mul_one, mul_div_cancel_right₀ _ unfiltered_product_pos.ne']

end Erdos1052.ForcedCore.CompositeRootsAt29179
