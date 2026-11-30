import research.erdos1052.FiveOddFourDeepChainAt29179ExteriorPair
import research.erdos1052.FiveOddFour199399LargeNext
import research.erdos1052.FiveOddFour29179ExpandedRootRectangle

/-! The certified 4999 supplier floor forces 524287 if 131071 is absent. -/

namespace Erdos1052.ForcedCore

private def setParentCap (p : ℕ) (cap : ℚ) (row : ParentWeight) : ParentWeight :=
  if row.prime = p then {row with cap} else row

@[simp] private theorem setParentCap_prime (p : ℕ) (cap : ℚ) (row : ParentWeight) :
    (setParentCap p cap row).prime = row.prime := by
  unfold setParentCap
  split <;> rfl

def lowerSpecialCap (rows : List ParentWeight) (p : ℕ) (cap : ℚ) : List ParentWeight :=
  rows.map (setParentCap p cap)

private theorem profileWeight_lowerSpecialCap_ne {rows : List ParentWeight} {p q : ℕ} {cap : ℚ}
    (ne : q ≠ p) : profileWeight (lowerSpecialCap rows p cap) q = profileWeight rows q := by
  unfold profileWeight lowerSpecialCap
  rw [List.find?_map]
  simp only [Function.comp_apply, setParentCap_prime]
  cases found : rows.find? (fun row => row.prime == q) with
  | none => rfl
  | some row =>
    have eq : row.prime = q := by simpa using List.find?_some found
    simp only [Option.map_some, setParentCap, eq, if_neg ne]

theorem profileWeight_lowerSpecialCap_eq {rows : List ParentWeight} {p : ℕ} {cap : ℚ}
    {row : ParentWeight} (found : rows.find? (fun entry => entry.prime == p) = some row) :
    profileWeight (lowerSpecialCap rows p cap) p = cap := by
  unfold profileWeight lowerSpecialCap
  rw [List.find?_map]
  simp only [Function.comp_apply, setParentCap_prime, found, Option.map_some]
  have eq : row.prime = p := by simpa using List.find?_some found
  simp only [setParentCap, if_pos eq]

theorem profileWeight_lowerSpecialCap_le {rows : List ParentWeight} {p : ℕ} {cap : ℚ}
    (lower : cap ≤ profileWeight rows p) (q : ℕ) :
    profileWeight (lowerSpecialCap rows p cap) q ≤ profileWeight rows q := by
  by_cases equal : q = p
  · subst q
    cases found : rows.find? (fun row => row.prime == p) with
    | none =>
      simp only [profileWeight, lowerSpecialCap, List.find?_map, Function.comp_apply,
        setParentCap_prime, found, Option.map_none]
      exact le_rfl
    | some row =>
      rw [profileWeight_lowerSpecialCap_eq found]
      exact lower
  · rw [profileWeight_lowerSpecialCap_ne equal]

theorem windowValue_le_of_weights_le {w w' : ℕ → ℚ}
    (le : ∀ p, w' p ≤ w p) (edge : ℕ → Bool) (K r : ℕ) :
    windowValue edge K w' r ≤ windowValue edge K w r := by
  unfold windowValue
  generalize List.range K = candidates
  induction candidates with
  | nil => exact le_rfl
  | cons j rest ih =>
    simp only [List.map_cons, maxList]
    apply max_le_max _ ih
    by_cases active : edge (primeParent r j) = true
    · simpa only [if_pos active] using
        mul_le_mul_of_nonneg_left (le (primeParent r j)) (by unfold abundance; positivity)
    · simp only [if_neg active]
      exact le_rfl

theorem directed_profile_lower_special_cap
    {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight} {p : ℕ} {cap : ℚ}
    (checked : directedProfileOK special edge rows = true)
    (specialPrime : p ∈ special) (one : 1 ≤ cap) (lower : cap ≤ profileWeight rows p) :
    directedProfileOK special edge (lowerSpecialCap rows p cap) = true := by
  apply List.all_eq_true.mpr
  intro row mem
  rcases List.mem_map.mp mem with ⟨entry, hentry, rfl⟩
  have old := of_decide_eq_true (List.all_eq_true.mp checked entry hentry)
  apply decide_eq_true
  by_cases equal : entry.prime = p
  · have ceiling := lower.trans (seededProfile_bounds (directed_profile_ranges checked) p).2
    simp only [setParentCap, equal]
    exact ⟨one, ceiling, fun ordinary => (ordinary specialPrime).elim⟩
  · simp only [setParentCap, if_neg equal]
    refine ⟨old.1, old.2.1, fun ordinary => ?_⟩
    exact (windowValue_le_of_weights_le (profileWeight_lowerSpecialCap_le lower)
      (edge entry.prime) entry.width entry.prime).trans (old.2.2 ordinary)

theorem directed_root_rectangle_le_of_lower_profile
    {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows rows' : List ParentWeight}
    {cutoff iMax jCount i j : ℕ} (keep : ℕ → Bool)
    (minimumCutoff : 2 ≤ cutoff)
    (oldChecked : directedProfileOK special edge rows = true)
    (newChecked : directedProfileOK special edge rows' = true)
    (lower : ∀ p, profileWeight rows' p ≤ profileWeight rows p)
    (first : i ∈ Finset.Icc 1 iMax) (second : j ∈ Finset.range jCount) :
    directedRootRectangleSizedAt iMax jCount cutoff keep rows' ≤
      directedRootRectangleSizedAt iMax jCount cutoff keep rows /
        directedRootFilteredFactorAt cutoff keep rows i j *
        directedRootFilteredFactorAt cutoff keep rows' i j := by
  let rectangle := Finset.Icc 1 iMax ×ˢ Finset.range jCount
  let entry := (i, j)
  let old (v : ℕ × ℕ) := directedRootFilteredFactorAt cutoff keep rows v.1 v.2
  let new (v : ℕ × ℕ) := directedRootFilteredFactorAt cutoff keep rows' v.1 v.2
  have mem : entry ∈ rectangle := Finset.mem_product.mpr ⟨first, second⟩
  have newOne (v : ℕ × ℕ) : 1 ≤ new v := directed_root_filtered_factor_at_one
    minimumCutoff (directed_profile_ranges newChecked) keep _ _
  have oldPositive : 0 < old entry := zero_lt_one.trans_le (directed_root_filtered_factor_at_one
    minimumCutoff (directed_profile_ranges oldChecked) keep i j)
  have entryBound (v : ℕ × ℕ) : new v ≤ old v := by
    unfold new old directedRootFilteredFactorAt directedRootFactorAt
    dsimp only
    split_ifs <;> try exact le_rfl
    exact mul_le_mul_of_nonneg_left (lower _) (by unfold abundance; positivity)
  have rootNew : directedRootRectangleSizedAt iMax jCount cutoff keep rows' =
      ∏ v ∈ rectangle, new v := (Finset.prod_product _ _ new).symm
  have rootOld : directedRootRectangleSizedAt iMax jCount cutoff keep rows =
      ∏ v ∈ rectangle, old v := (Finset.prod_product _ _ old).symm
  rw [rootNew, rootOld]
  change (∏ v ∈ rectangle, new v) ≤ (∏ v ∈ rectangle, old v) / old entry * new entry
  calc
    _ = (∏ v ∈ rectangle.erase entry, new v) * new entry :=
      (Finset.prod_erase_mul _ _ mem).symm
    _ ≤ (∏ v ∈ rectangle.erase entry, old v) * new entry :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod (fun v _ => zero_le_one.trans (newOne v)) (fun v _ => entryBound v))
        (zero_le_one.trans (newOne entry))
    _ = _ := by
      rw [← Finset.prod_erase_mul _ _ mem, mul_div_cancel_right₀ _ oldPositive.ne']

open MandatoryRootsAt29179

private abbrev commonRows := oddFourDeepChainMandatoryRootsAt29179Rows
abbrev rowsWith4999Cap := lowerSpecialCap commonRows 4999 (63987200/63987198 : ℚ)

set_option maxRecDepth 16000 in
theorem rowsWith4999Cap_checked :
    directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge 11) rowsWith4999Cap = true :=
  directed_profile_lower_special_cap rowsChecked (by decide +kernel)
    (by norm_num) (by decide +kernel)

theorem root_entry_weight {rows : List ParentWeight} {i j p : ℕ} {keep : ℕ → Bool}
    (formula : 2^i*5^j-1 = p) (odd : Odd (i+j)) (small : p ≤ 57600000)
    (prime : Nat.Prime p) (retained : keep p = true) :
    directedRootFilteredFactorAt 57600000 keep rows i j = abundance p * profileWeight rows p := by
  simp only [directedRootFilteredFactorAt, directedRootFactorAt, formula, retained, if_true,
    if_pos odd, if_pos small, if_pos prime]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem directed_profile_of_more_special
    {special larger : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true) (subset : special ⊆ larger) :
    directedProfileOK larger edge rows = true := by
  apply List.all_eq_true.mpr
  intro row mem
  have old := of_decide_eq_true (List.all_eq_true.mp checked row mem)
  exact decide_eq_true ⟨old.1, old.2.1, fun ordinary => old.2.2 (fun h => ordinary (subset h))⟩

abbrev keepWithout131071 := oddFourHigh1459KeepAt 131071 57600000
private abbrev factor131071 := abundance 131071 * (16777088/16777083 : ℚ)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem common_rectangle_without_131071 :
    directedRootRectangleSizedAt 26 13 57600000 keepWithout131071 commonRows ≤
      rootCaps.prod / factor131071 := by
  have drop : keepWithout131071 (2^17*5^0-1) = false :=
    high1459_keep_missing_false (by decide)
  have removed := directed_root_rectangle_remove
    (keep:=oddFourDeepChainMandatoryRootsAt29179Keep) (restricted:=keepWithout131071)
    (by decide : 2≤57600000) rowsChecked (fun _ h => high1459_keep_to_11 h)
    (by decide : 17∈Finset.Icc 1 26) (by decide : 0∈Finset.range 13) drop
  have entry : directedRootFilteredFactorAt 57600000 oddFourDeepChainMandatoryRootsAt29179Keep
      commonRows 17 0 = factor131071 := by
    rw [root_entry_weight (p:=131071) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have capList : (∏ i ∈ Finset.Icc 1 26, rootCaps[i-1]!) = rootCaps.prod := by decide +kernel
  rw [rootProduct, entry, capList] at removed
  exact removed


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 512 in
theorem root_bound_with_4999_cap {P : Finset ℕ} (absent : 524287 ∉ P) :
    OddFourHigh1459RootBound P rowsWith4999Cap 131071 57600000 26 13 37
      (directedRootTailFactor 26 13) := by
  let firstKeep := keepWithout131071
  let keep (p : ℕ) := firstKeep p && decide (p ≠ 524287)
  let first := factor131071
  let second := abundance 524287 * (29360072/29360043 : ℚ)
  let old := abundance 4999 * (3004399/3004398 : ℚ)
  let new := abundance 4999 * (63987200/63987198 : ℚ)
  have dropSecond : keep (2^19*5^0-1) = false := by
    change (firstKeep 524287 && decide (524287 ≠ 524287)) = false
    simp
  have secondChange := directed_root_rectangle_remove
    (keep:=firstKeep) (restricted:=keep) (by decide : 2≤57600000) rowsChecked
    (fun _ h => by
      simp only [keep, Bool.and_eq_true] at h
      exact h.1) (by decide : 19∈Finset.Icc 1 26) (by decide : 0∈Finset.range 13) dropSecond
  have secondEntry : directedRootFilteredFactorAt 57600000 firstKeep commonRows 19 0 = second := by
    rw [root_entry_weight (p:=524287) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have oldEntry : directedRootFilteredFactorAt 57600000 keep commonRows 3 4 = old := by
    rw [root_entry_weight (p:=4999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have newEntry : directedRootFilteredFactorAt 57600000 keep rowsWith4999Cap 3 4 = new := by
    rw [root_entry_weight (p:=4999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have reweighted := directed_root_rectangle_le_of_lower_profile keep
    (by decide : 2≤57600000) rowsChecked rowsWith4999Cap_checked
    (profileWeight_lowerSpecialCap_le (by decide +kernel))
    (by decide : 3∈Finset.Icc 1 26) (by decide : 4∈Finset.range 13)
  have secondNonnegative : 0 ≤ second := by norm_num [second, abundance]
  have oldNonnegative : 0 ≤ old := by norm_num [old, abundance]
  have newNonnegative : 0 ≤ new := by norm_num [new, abundance]
  rw [secondEntry] at secondChange
  rw [oldEntry, newEntry] at reweighted
  have bound := reweighted.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (secondChange.trans
      (div_le_div_of_nonneg_right common_rectangle_without_131071 secondNonnegative)) oldNonnegative) newNonnegative)
  have headWeight : profileWeight rowsWith4999Cap 3 = profileWeight commonRows 3 :=
    profileWeight_lowerSpecialCap_ne (by decide)
  have gap : (1+1/(2:ℚ)^37)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rowsWith4999Cap 3)*
      directedRootRectangleSizedAt 26 13 57600000 keep rowsWith4999Cap*directedRootTailFactor 26 13) < 2 := by
    rw [headWeight]
    calc
      _ ≤ (1+1/(2:ℚ)^37)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight commonRows 3)*
          (rootCaps.prod / first / second / old * new)*directedRootTailFactor 26 13) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by decide +kernel)
        exact mul_le_mul_of_nonneg_left bound (by decide +kernel)
      _ = fullRootBound / first / second / old * new := by unfold fullRootBound; ring
      _ ≤ (20000221/10000000:ℚ) / first / second / old * new :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right fullRootBound_le (by norm_num [first, factor131071, abundance]))
            secondNonnegative) oldNonnegative) newNonnegative
      _ < 2 := by norm_num [first, factor131071, second, old, new, abundance]
  refine ⟨keep, ?_, gap⟩
  intro p hp h
  simp only [keep, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h, fun eq => absent (eq ▸ hp)⟩

private def commonProfileCaps29179 : Finset (ℕ × ℚ) :=
  {(2557, 526742/526740), (126949, 40623680/40623678), (163819,
   65199962/65199960), (19477, 12192602/12192600), (389539, 49860992/49860990), (49957,
   25577984/25577982), (255847, 92616614/92616612), (623263, 4986104/4986102), (62497,
   4999760/4999758), (1249939, 182491094/182491092), (9999511, 319984352/319984350), (2497849,
   304737578/304737576), (262111, 13105550/13105548), (524221, 16775072/16775070), (2620927,
   20967416/20967414), (5408917, 108178340/108178338)}

private def commonProfileLinks29179 : Finset (ℕ × ℕ) :=
  {(127849, 2557), (2557, 1279), (2539, 127), (9739, 487), (19477, 9739), (24979,
   1249), (15991, 1999), (31981, 15991), (49957, 24979), (623263, 19477), (62497,
   31249), (1249939, 62497), (29179, 1459), (9999511, 1249939), (2497849, 49957)}

set_option maxRecDepth 16000 in
theorem excludes_using_reweighted_profile_29179 {a e : ℕ} {P special : Finset ℕ}
    {rows : List ParentWeight}
    (checked : directedProfileOK special (oddFourHigh1459Edge 131071) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (caps : ∀ cap ∈ commonProfileCaps29179, cap.2 ≤ profileWeight rows cap.1)
    (links : ∀ link ∈ commonProfileLinks29179,
      abundance link.1 * profileWeight rows link.1 ≤ profileWeight rows link.2)
    (link524221 : 524221∈P → abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (link389539 : 389539∈P → abundance 389539*profileWeight rows 389539≤profileWeight rows 19477)
    (rootBound : OddFourHigh1459RootBound P rows 131071 57600000 26 13 37
      (directedRootTailFactor 26 13))
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (charge2539 : ∀ p∈P, 2539∣p+1 → 126949≤p →
      abundance p*profileWeight rows p≤profileWeight rows 2539)
    (charge31981 : ∀ p∈P, 31981∣p+1 → 255847≤p →
      abundance p*profileWeight rows p≤profileWeight rows 31981)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainAt29179Special → q∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have aLower := five_odd_four_core_binary_exponent_at_least_37 (by omega : 0<a) prime balance core
  exact five_odd_four_deep_chain_at29179_excludes_with_2539_charge_and_root_bound
    (by decide : 2≤57600000) checked slotCap
    (caps (2557, 526742/526740) (by decide +kernel)) charge2539
    (caps (126949, 40623680/40623678) (by decide +kernel)) (caps (163819, 65199962/65199960) (by decide +kernel))
    (caps (19477, 12192602/12192600) (by decide +kernel)) (caps (389539, 49860992/49860990) (by decide +kernel))
    (caps (49957, 25577984/25577982) (by decide +kernel)) (caps (255847, 92616614/92616612) (by decide +kernel))
    (caps (623263, 4986104/4986102) (by decide +kernel)) (caps (62497, 4999760/4999758) (by decide +kernel))
    (caps (1249939, 182491094/182491092) (by decide +kernel))
    (caps (9999511, 319984352/319984350) (by decide +kernel))
    (caps (2497849, 304737578/304737576) (by decide +kernel)) (caps (262111, 13105550/13105548) (by decide +kernel))
    (caps (524221, 16775072/16775070) (by decide +kernel)) (caps (2620927, 20967416/20967414) (by decide +kernel))
    (caps (5408917, 108178340/108178338) (by decide +kernel))
    (fun _ => links (127849, 2557) (by decide +kernel))
    (links (2557, 1279) (by decide +kernel)) (links (2539, 127) (by decide +kernel)) (links (9739, 487) (by decide +kernel))
    (links (19477, 9739) (by decide +kernel)) (links (24979, 1249) (by decide +kernel))
    (links (15991, 1999) (by decide +kernel)) (links (31981, 15991) (by decide +kernel))
    (links (49957, 24979) (by decide +kernel)) link389539
    (links (623263, 19477) (by decide +kernel)) (links (62497, 31249) (by decide +kernel))
    (links (1249939, 62497) (by decide +kernel)) (links (29179, 1459) (by decide +kernel))
    (links (9999511, 1249939) (by decide +kernel)) (links (2497849, 49957) (by decide +kernel))
    link524221
    (by decide : 2≤26) (by decide : 1≤13) le_rfl aLower rootBound prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    (by norm_num) (by decide) (by decide) absent supplierCharges charge31981 chargeExtra

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem excludes_using_4999_profile_29179 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P)
    (rootBound : OddFourHigh1459RootBound P rowsWith4999Cap 131071 57600000 26 13 37
      (directedRootTailFactor 26 13)) : False := by
  have cap31981 : (1023392/1023390:ℚ)≤profileWeight rowsWith4999Cap 31981 := by decide +kernel
  have link255847 : abundance 255847*profileWeight rowsWith4999Cap 255847≤profileWeight rowsWith4999Cap 31981 :=
    by decide +kernel
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have restricted : directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge 131071)
      rowsWith4999Cap = true :=
    directed_profile_of_restricting_edges rowsWith4999Cap_checked (fun _ _ h => high1459_edge_to_11 h)
  have oldCharges := five_odd_four_refined_supplier_charges rowsChecked
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at rowsChecked (by decide) lo (by decide +kernel))
  have transfer {p q : ℕ} (different : q ≠ 4999)
      (old : abundance p * profileWeight commonRows p ≤ profileWeight commonRows q) :
      abundance p * profileWeight rowsWith4999Cap p ≤ profileWeight rowsWith4999Cap q := by
    rw [profileWeight_lowerSpecialCap_ne different]
    exact (mul_le_mul_of_nonneg_left
      (profileWeight_lowerSpecialCap_le (by decide +kernel) p) (by unfold abundance; positivity)).trans old
  have supplierCharges : OddFourDeepChainSupplierCharges P rowsWith4999Cap := by
    refine ⟨fun p hp div lo => transfer (by decide) (oldCharges.at8191 p hp div lo),
      ?_,
      fun p hp div lo => transfer (by decide) (oldCharges.at5119 p hp div lo),
      fun p hp div => transfer (by decide) (oldCharges.at127849 p hp div),
      fun p hp div => transfer (by decide) (oldCharges.at29179 p hp div)⟩
    intro p hp div _
    have options := five_odd_four_29179_4999_medium_supplier_cases
      prime balance no2mod3 no313 required hp div
    have lo : 63987199 ≤ p := by omega
    exact directed_profile_charge_at restricted (by decide) lo (by decide +kernel)
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight rowsWith4999Cap p≤profileWeight rowsWith4999Cap 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link255847
    · exact directed_profile_charge_at restricted (by decide) large
        ((show terminalFactor 1023391≤1023392/1023390 by norm_num [terminalFactor]).trans cap31981)
  exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    rootBound prime balance odd a3 no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent supplierCharges
    (five_odd_four_deep_chain_default_2539_charge restricted (by decide +kernel) (by decide +kernel)
      prime balance no2mod3 core) charge31981
    (fun _ _ _ _ mem outside _ => (outside mem).elim)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_has_131071_or_524287 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    : 131071 ∈ P ∨ 524287 ∈ P := by
  by_contra absent
  push Not at absent
  exact excludes_using_4999_profile_29179 prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    absent.1 (root_bound_with_4999_cap absent.2)

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_three_more_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) : 127849 ∈ P ∧ 199999 ∈ P ∧ 524287 ∈ P := by
  have pair := (five_odd_four_29179_exterior_alternatives prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477).resolve_left absent
  have third := (five_odd_four_29179_has_131071_or_524287 prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477).resolve_left absent
  exact ⟨pair.1, pair.2.1, third⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 512 in
private theorem root_bound_of_reweighting_with_filter {P : Finset ℕ} {rows : List ParentWeight}
    {ratio : ℚ} {keep : ℕ → Bool} (retains : ∀ p∈P, keepWithout131071 p = true → keep p = true)
    (three : profileWeight rows 3 = profileWeight commonRows 3)
    (bound : directedRootRectangleSizedAt 26 13 57600000 keep rows ≤
      rootCaps.prod / factor131071 * ratio)
    (nonnegative : 0 ≤ ratio) (margin : (20000221/10000000 : ℚ) / factor131071 * ratio < 2) :
    OddFourHigh1459RootBound P rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) := by
  refine ⟨keep, retains, ?_⟩
  rw [three]
  calc
    _ ≤ (1+1/(2:ℚ)^37)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight commonRows 3)*
        (rootCaps.prod / factor131071 * ratio)*directedRootTailFactor 26 13) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by decide +kernel)
      exact mul_le_mul_of_nonneg_left bound (by decide +kernel)
    _ = fullRootBound / factor131071 * ratio := by unfold fullRootBound; ring
    _ ≤ (20000221/10000000 : ℚ) / factor131071 * ratio :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right fullRootBound_le
        (by norm_num [factor131071, abundance])) nonnegative
    _ < 2 := margin

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 512 in
private theorem root_bound_of_reweighting {P : Finset ℕ} {rows : List ParentWeight} {ratio : ℚ}
    (three : profileWeight rows 3 = profileWeight commonRows 3)
    (bound : directedRootRectangleSizedAt 26 13 57600000 keepWithout131071 rows ≤
      rootCaps.prod / factor131071 * ratio)
    (nonnegative : 0 ≤ ratio) (margin : (20000221/10000000 : ℚ) / factor131071 * ratio < 2) :
    OddFourHigh1459RootBound P rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) :=
  root_bound_of_reweighting_with_filter (fun _ _ h => h) three bound nonnegative margin

private abbrev special51199 := insert 51199 (insert 102397 oddFourDeepChainAt29179Special)
private abbrev rowsWith102397Cap := lowerSpecialCap commonRows 102397 (20479400/20479398 : ℚ)
private abbrev rowsWith51199Cap :=
  lowerSpecialCap rowsWith102397Cap 51199 (abundance 102397 * (20479400/20479398 : ℚ))

private theorem common_rows_checked_with_special51199 :
    directedProfileOK special51199 (oddFourHigh1459Edge 11) commonRows = true :=
  directed_profile_of_more_special rowsChecked
    (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))

set_option maxRecDepth 16000 in
private theorem rowsWith51199Cap_checked :
    directedProfileOK special51199 (oddFourHigh1459Edge 11) rowsWith51199Cap = true := by
  have check102397 : directedProfileOK special51199 (oddFourHigh1459Edge 11)
      rowsWith102397Cap = true :=
    directed_profile_lower_special_cap common_rows_checked_with_special51199 (by decide +kernel)
      (by norm_num) (by decide +kernel)
  exact directed_profile_lower_special_cap check102397 (by decide +kernel)
    (by norm_num [abundance]) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root_bound_with_51199_cap {P : Finset ℕ} :
    OddFourHigh1459RootBound P rowsWith51199Cap 131071 57600000 26 13 37
      (directedRootTailFactor 26 13) := by
  let old := abundance 51199 * (32767360/32766877 : ℚ)
  let new := abundance 51199 * (abundance 102397 * (20479400/20479398 : ℚ))
  have oldEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 commonRows 11 2 = old := by
    rw [root_entry_weight (p:=51199) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have newEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith51199Cap 11 2 =
      new := by
    rw [root_entry_weight (p:=51199) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have weights (p : ℕ) : profileWeight rowsWith51199Cap p ≤ profileWeight commonRows p :=
    (profileWeight_lowerSpecialCap_le (by decide +kernel) p).trans
      (profileWeight_lowerSpecialCap_le (by decide +kernel) p)
  have reweighted := directed_root_rectangle_le_of_lower_profile keepWithout131071
    (by decide : 2≤57600000) common_rows_checked_with_special51199 rowsWith51199Cap_checked weights
    (by decide : 11∈Finset.Icc 1 26) (by decide : 2∈Finset.range 13)
  rw [oldEntry, newEntry] at reweighted
  have oldPositive : 0 < old := by norm_num [old, abundance]
  have newNonnegative : 0 ≤ new := by norm_num [new, abundance]
  refine root_bound_of_reweighting (ratio:=new / old) (by decide +kernel) ?_
    (div_nonneg newNonnegative oldPositive.le) (by norm_num [factor131071, old, new, abundance])
  calc
    _ ≤ (rootCaps.prod / factor131071) / old * new :=
      reweighted.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right common_rectangle_without_131071 oldPositive.le) newNonnegative)
    _ = _ := by ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_has_131071_or_204793 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    : 131071 ∈ P ∨ 204793 ∈ P := by
  by_contra absent
  push Not at absent
  have cap31981 : (1023392/1023390:ℚ)≤profileWeight rowsWith51199Cap 31981 := by decide +kernel
  have link255847 : abundance 255847*profileWeight rowsWith51199Cap 255847≤profileWeight rowsWith51199Cap 31981 :=
    by decide +kernel
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have restricted : directedProfileOK special51199 (oddFourHigh1459Edge 131071)
      rowsWith51199Cap = true :=
    directed_profile_of_restricting_edges rowsWith51199Cap_checked (fun _ _ h => high1459_edge_to_11 h)
  have supplierCharges := five_odd_four_refined_supplier_charges restricted
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at restricted (by decide) lo (by decide +kernel))
  have supplier51199 := five_odd_four_51199_supplied_by_102397_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (mem : q∈special51199)
      (outside : q∉oddFourDeepChainAt29179Special) (div : q∣p+1) :
      abundance p * profileWeight rowsWith51199Cap p ≤ profileWeight rowsWith51199Cap q := by
    simp only [special51199, Finset.mem_insert] at mem
    rcases mem with rfl | rfl | base
    · rw [supplier51199.2.2.1 p hp div]
      decide +kernel
    · obtain ⟨r, hr, dr, options⟩ := supplier51199.2.2.2
      rw [← unique 102397 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr] at options
      have lo := options.resolve_left (fun eq => absent.2 (eq ▸ hp))
      exact directed_profile_charge_at restricted (by decide) lo (by decide +kernel)
    · exact (outside base).elim
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight rowsWith51199Cap p≤profileWeight rowsWith51199Cap 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link255847
    · exact directed_profile_charge_at restricted (by decide) large
        ((show terminalFactor 1023391≤1023392/1023390 by norm_num [terminalFactor]).trans cap31981)
  exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    root_bound_with_51199_cap prime balance odd a3 no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent.1 supplierCharges
    (five_odd_four_deep_chain_default_2539_charge restricted (by decide +kernel) (by decide +kernel)
      prime balance no2mod3 core) charge31981
    chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_four_more_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) : 127849 ∈ P ∧ 199999 ∈ P ∧ 204793 ∈ P ∧ 524287 ∈ P := by
  have three := five_odd_four_29179_three_more_if_131071_absent prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent
  have fourth := (five_odd_four_29179_has_131071_or_204793 prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477).resolve_left absent
  exact ⟨three.1, three.2.1, fourth, three.2.2⟩

private theorem profileWeight_cons (entry : ParentWeight) (rows : List ParentWeight) (p : ℕ) :
    profileWeight (entry :: rows) p =
      if entry.prime = p then entry.cap else profileWeight rows p := by
  by_cases equal : entry.prime = p
  · simp [profileWeight, equal]
  · have different : (entry.prime == p) = false := by simpa using equal
    simp only [profileWeight, List.find?_cons, different, if_neg equal]

theorem profileWeight_cons_le {entry : ParentWeight} {rows : List ParentWeight}
    (lower : entry.cap ≤ profileWeight rows entry.prime) (p : ℕ) :
    profileWeight (entry :: rows) p ≤ profileWeight rows p := by
  rw [profileWeight_cons]
  split
  · rename_i equal
    subst p
    exact lower
  · exact le_rfl

theorem directed_profile_cons_special
    {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight} {entry : ParentWeight}
    (checked : directedProfileOK special edge rows = true) (specialPrime : entry.prime ∈ special)
    (one : 1 ≤ entry.cap) (lower : entry.cap ≤ profileWeight rows entry.prime) :
    directedProfileOK special edge (entry :: rows) = true := by
  apply List.all_eq_true.mpr
  intro row mem
  rcases List.mem_cons.mp mem with rfl | original
  · have ceiling := lower.trans (seededProfile_bounds (directed_profile_ranges checked) _).2
    exact decide_eq_true ⟨one, ceiling, fun ordinary => (ordinary specialPrime).elim⟩
  · have old := of_decide_eq_true (List.all_eq_true.mp checked row original)
    apply decide_eq_true
    refine ⟨old.1, old.2.1, fun ordinary => ?_⟩
    exact (windowValue_le_of_weights_le (profileWeight_cons_le lower)
      (edge row.prime) row.width row.prime).trans (old.2.2 ordinary)

private abbrev special1023391 := insert 1023391 oddFourDeepChainAt29179Special
private abbrev entry1023391 : ParentWeight := ⟨1023391, 0, 20467820/20467818⟩
private abbrev cap31981High := abundance 1023391 * entry1023391.cap
private abbrev cap15991High := abundance 31981 * cap31981High
private abbrev cap1999High := abundance 15991 * cap15991High
private abbrev rowsWith1023391 := entry1023391 :: rowsWith4999Cap
private abbrev rowsWith31981Cap := lowerSpecialCap rowsWith1023391 31981 cap31981High
private abbrev rowsWith15991Cap := lowerSpecialCap rowsWith31981Cap 15991 cap15991High
private abbrev rowsWith1999Cap := lowerSpecialCap rowsWith15991Cap 1999 cap1999High

private theorem rowsWith4999Cap_checked_with_special1023391 :
    directedProfileOK special1023391 (oddFourHigh1459Edge 11) rowsWith4999Cap = true :=
  directed_profile_of_more_special rowsWith4999Cap_checked (fun _ h => Finset.mem_insert_of_mem h)

set_option maxRecDepth 16000 in
private theorem rowsWith1999Cap_checked :
    directedProfileOK special1023391 (oddFourHigh1459Edge 11) rowsWith1999Cap = true := by
  have first : directedProfileOK special1023391 (oddFourHigh1459Edge 11) rowsWith1023391 = true :=
    directed_profile_cons_special rowsWith4999Cap_checked_with_special1023391
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have second : directedProfileOK special1023391 (oddFourHigh1459Edge 11) rowsWith31981Cap = true :=
    directed_profile_lower_special_cap first (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have third : directedProfileOK special1023391 (oddFourHigh1459Edge 11) rowsWith15991Cap = true :=
    directed_profile_lower_special_cap second (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact directed_profile_lower_special_cap third (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem weight_rowsWith1999Cap_le_4999 (p : ℕ) :
    profileWeight rowsWith1999Cap p ≤ profileWeight rowsWith4999Cap p := calc
  _ ≤ profileWeight rowsWith15991Cap p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ profileWeight rowsWith31981Cap p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ profileWeight rowsWith1023391 p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ _ := profileWeight_cons_le (by decide +kernel) p

private theorem unchanged_weight_rowsWith1999Cap {q : ℕ}
    (notChanged : q ∉ ({4999, 1999, 15991, 31981, 1023391} : Finset ℕ)) :
    profileWeight rowsWith1999Cap q = profileWeight commonRows q := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at notChanged
  obtain ⟨q4999, q1999, q15991, q31981, q1023391⟩ := notChanged
  rw [show profileWeight rowsWith1999Cap q = profileWeight rowsWith15991Cap q
      from profileWeight_lowerSpecialCap_ne q1999,
    show profileWeight rowsWith15991Cap q = profileWeight rowsWith31981Cap q
      from profileWeight_lowerSpecialCap_ne q15991,
    show profileWeight rowsWith31981Cap q = profileWeight rowsWith1023391 q
      from profileWeight_lowerSpecialCap_ne q31981]
  change profileWeight (entry1023391 :: rowsWith4999Cap) q = profileWeight commonRows q
  rw [profileWeight_cons, if_neg (show entry1023391.prime ≠ q from Ne.symm q1023391)]
  exact profileWeight_lowerSpecialCap_ne q4999

private abbrev factor4999Before := abundance 4999 * (3004399/3004398 : ℚ)
private abbrev factor4999After := abundance 4999 * (63987200/63987198 : ℚ)
private abbrev ratio4999 := factor4999After / factor4999Before

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem rectangle_with_4999_reweighted :
    directedRootRectangleSizedAt 26 13 57600000 keepWithout131071 rowsWith4999Cap ≤
      rootCaps.prod / factor131071 * ratio4999 := by
  have oldEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 commonRows 3 4 =
      factor4999Before := by
    rw [root_entry_weight (p:=4999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have newEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 3 4 =
      factor4999After := by
    rw [root_entry_weight (p:=4999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have moved := directed_root_rectangle_le_of_lower_profile keepWithout131071
    (by decide : 2≤57600000) rowsChecked rowsWith4999Cap_checked
    (profileWeight_lowerSpecialCap_le (by decide +kernel))
    (by decide : 3∈Finset.Icc 1 26) (by decide : 4∈Finset.range 13)
  rw [oldEntry, newEntry] at moved
  calc
    _ ≤ rootCaps.prod / factor131071 / factor4999Before * factor4999After :=
      moved.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        common_rectangle_without_131071 (by norm_num [factor4999Before, abundance]))
        (by norm_num [factor4999After, abundance]))
    _ = _ := by unfold ratio4999; ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root_bound_after_4999_reweighting {P special : Finset ℕ}
    {rows : List ParentWeight} {i j : ℕ} {old new : ℚ}
    (subset : oddFourDeepChainAt29179Special ⊆ special)
    (checked : directedProfileOK special (oddFourHigh1459Edge 11) rows = true)
    (weights : ∀ p, profileWeight rows p ≤ profileWeight rowsWith4999Cap p)
    (first : i∈Finset.Icc 1 26) (second : j∈Finset.range 13)
    (oldEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap i j = old)
    (newEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rows i j = new)
    (oldPositive : 0 < old) (newNonnegative : 0 ≤ new)
    (three : profileWeight rows 3 = profileWeight commonRows 3)
    (margin : (20000221/10000000 : ℚ) / factor131071 * (ratio4999 * (new/old)) < 2) :
    OddFourHigh1459RootBound P rows 131071 57600000 26 13 37
      (directedRootTailFactor 26 13) := by
  have previous := directed_profile_of_more_special rowsWith4999Cap_checked subset
  have moved := directed_root_rectangle_le_of_lower_profile keepWithout131071
    (by decide : 2≤57600000) previous checked weights first second
  rw [oldEntry, newEntry] at moved
  refine root_bound_of_reweighting (ratio:=ratio4999 * (new/old)) three ?_
    (mul_nonneg (by norm_num [ratio4999, factor4999Before, factor4999After, abundance])
      (div_nonneg newNonnegative oldPositive.le)) margin
  calc
    _ ≤ rootCaps.prod / factor131071 * ratio4999 / old * new :=
      moved.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right rectangle_with_4999_reweighted oldPositive.le) newNonnegative)
    _ = _ := by ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root_bound_with_1999_cap {P : Finset ℕ} :
    OddFourHigh1459RootBound P rowsWith1999Cap 131071 57600000 26 13 37
      (directedRootTailFactor 26 13) := by
  let old1999 := abundance 1999 * (23156416/23154153 : ℚ)
  let new1999 := abundance 1999 * cap1999High
  have oldEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 4 3 =
      old1999 := by
    rw [root_entry_weight (p:=1999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have newEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith1999Cap 4 3 =
      new1999 := by
    rw [root_entry_weight (p:=1999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  exact root_bound_after_4999_reweighting (fun _ h => Finset.mem_insert_of_mem h)
    rowsWith1999Cap_checked weight_rowsWith1999Cap_le_4999
    (by decide : 4∈Finset.Icc 1 26) (by decide : 3∈Finset.range 13)
    oldEntry newEntry (by norm_num [old1999, abundance])
    (by norm_num [new1999, cap1999High, cap15991High, cap31981High, entry1023391, abundance])
    (unchanged_weight_rowsWith1999Cap (by decide))
    (by norm_num [factor131071, ratio4999, factor4999Before, factor4999After,
      old1999, new1999, cap1999High, cap15991High, cap31981High, entry1023391, abundance])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_has_131071_or_255847 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    : 131071 ∈ P ∨ 255847 ∈ P := by
  by_contra absent
  push Not at absent
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have restricted : directedProfileOK special1023391 (oddFourHigh1459Edge 131071)
      rowsWith1999Cap = true :=
    directed_profile_of_restricting_edges rowsWith1999Cap_checked (fun _ _ h => high1459_edge_to_11 h)
  have oldCharges := five_odd_four_refined_supplier_charges rowsChecked
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at rowsChecked (by decide) lo (by decide +kernel))
  have transfer {p q : ℕ} (different : q ∉ ({4999, 1999, 15991, 31981, 1023391} : Finset ℕ))
      (old : abundance p * profileWeight commonRows p ≤ profileWeight commonRows q) :
      abundance p * profileWeight rowsWith1999Cap p ≤ profileWeight rowsWith1999Cap q := by
    rw [unchanged_weight_rowsWith1999Cap different]
    have lower : profileWeight rowsWith1999Cap p ≤ profileWeight commonRows p :=
      (weight_rowsWith1999Cap_le_4999 p).trans (profileWeight_lowerSpecialCap_le (by decide +kernel) p)
    exact (mul_le_mul_of_nonneg_left lower (by unfold abundance; positivity)).trans old
  have supplierCharges : OddFourDeepChainSupplierCharges P rowsWith1999Cap := by
    refine ⟨fun p hp div lo => transfer (by decide) (oldCharges.at8191 p hp div lo),
      ?_,
      fun p hp div lo => transfer (by decide) (oldCharges.at5119 p hp div lo),
      fun p hp div => transfer (by decide) (oldCharges.at127849 p hp div),
      fun p hp div => transfer (by decide) (oldCharges.at29179 p hp div)⟩
    intro p hp div _
    have options := five_odd_four_29179_4999_medium_supplier_cases
      prime balance no2mod3 no313 required hp div
    have lo : 63987199 ≤ p := by omega
    exact directed_profile_charge_at restricted (by decide) lo (by decide +kernel)
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight rowsWith1999Cap p≤profileWeight rowsWith1999Cap 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact (absent.2 hp).elim
    · rcases five_odd_four_31981_next_supplier_cases prime balance no2mod3 core hp div large with rfl|tail
      · decide +kernel
      · exact directed_profile_charge_at restricted (by decide) tail (by decide +kernel)
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (_ : q∈P) (mem : q∈special1023391)
      (outside : q∉oddFourDeepChainAt29179Special) (div : q∣p+1) :
      abundance p * profileWeight rowsWith1999Cap p ≤ profileWeight rowsWith1999Cap q := by
    rcases (Finset.mem_insert.mp mem).resolve_right outside with rfl
    have floor := five_odd_four_1023391_supplier_floor prime balance no2mod3 core hp div
    exact directed_profile_charge_at restricted (by decide) floor (by decide +kernel)
  exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    root_bound_with_1999_cap prime balance odd a3 no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent.1 supplierCharges
    (five_odd_four_deep_chain_default_2539_charge restricted (by decide +kernel) (by decide +kernel)
      prime balance no2mod3 core) charge31981
    chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_five_more_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) : 127849 ∈ P ∧ 199999 ∈ P ∧ 204793 ∈ P ∧ 255847 ∈ P ∧ 524287 ∈ P := by
  have fourMore := five_odd_four_29179_four_more_if_131071_absent prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent
  have fifth := (five_odd_four_29179_has_131071_or_255847 prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477).resolve_left absent
  exact ⟨fourMore.1, fourMore.2.1, fourMore.2.2.1, fifth, fourMore.2.2.2⟩

private abbrev special510463 := insert 997 (insert 510463 oddFourDeepChainAt29179Special)
private abbrev entry510463 : ParentWeight := ⟨510463, 0, 25523150/25523148⟩
private abbrev cap997High := abundance 510463 * entry510463.cap
private abbrev cap499High := abundance 997 * cap997High
private abbrev rowsWith510463 := entry510463 :: rowsWith4999Cap
private abbrev rowsWith997Cap := lowerSpecialCap rowsWith510463 997 cap997High
private abbrev rowsWith499Cap := lowerSpecialCap rowsWith997Cap 499 cap499High

set_option maxRecDepth 16000 in
private theorem rowsWith499Cap_checked :
    directedProfileOK special510463 (oddFourHigh1459Edge 11) rowsWith499Cap = true := by
  have widened : directedProfileOK special510463 (oddFourHigh1459Edge 11) rowsWith4999Cap = true :=
    directed_profile_of_more_special rowsWith4999Cap_checked
      (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have first : directedProfileOK special510463 (oddFourHigh1459Edge 11) rowsWith510463 = true :=
    directed_profile_cons_special widened (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have second : directedProfileOK special510463 (oddFourHigh1459Edge 11) rowsWith997Cap = true :=
    directed_profile_lower_special_cap first (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact directed_profile_lower_special_cap second (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem weight_rowsWith499Cap_le_4999 (p : ℕ) :
    profileWeight rowsWith499Cap p ≤ profileWeight rowsWith4999Cap p := calc
  _ ≤ profileWeight rowsWith997Cap p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ profileWeight rowsWith510463 p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ _ := profileWeight_cons_le (by decide +kernel) p

set_option maxRecDepth 16000 in
private theorem unchanged_weight_rowsWith499Cap {q : ℕ}
    (notChanged : q ∉ ({4999, 499, 997, 510463} : Finset ℕ)) :
    profileWeight rowsWith499Cap q = profileWeight commonRows q := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at notChanged
  obtain ⟨q4999, q499, q997, q510463⟩ := notChanged
  rw [show profileWeight rowsWith499Cap q = profileWeight rowsWith997Cap q
      from profileWeight_lowerSpecialCap_ne q499,
    show profileWeight rowsWith997Cap q = profileWeight rowsWith510463 q
      from profileWeight_lowerSpecialCap_ne q997]
  change profileWeight (entry510463 :: rowsWith4999Cap) q = profileWeight commonRows q
  rw [profileWeight_cons, if_neg (show entry510463.prime ≠ q from Ne.symm q510463)]
  exact profileWeight_lowerSpecialCap_ne q4999

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root_bound_with_499_cap {P : Finset ℕ} :
    OddFourHigh1459RootBound P rowsWith499Cap 131071 57600000 26 13 37
      (directedRootTailFactor 26 13) := by
  let old499 := abundance 499 * (14471000/14456427 : ℚ)
  let new499 := abundance 499 * cap499High
  have oldEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 2 3 =
      old499 := by
    rw [root_entry_weight (p:=499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have newEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith499Cap 2 3 =
      new499 := by
    rw [root_entry_weight (p:=499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  exact root_bound_after_4999_reweighting
    (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rowsWith499Cap_checked weight_rowsWith499Cap_le_4999
    (by decide : 2∈Finset.Icc 1 26) (by decide : 3∈Finset.range 13)
    oldEntry newEntry (by norm_num [old499, abundance])
    (by norm_num [new499, cap499High, cap997High, entry510463, abundance])
    (unchanged_weight_rowsWith499Cap (by decide))
    (by norm_num [factor131071, ratio4999, factor4999Before, factor4999After,
      old499, new499, cap499High, cap997High, entry510463, abundance])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_has_131071_or_199399 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    : 131071 ∈ P ∨ 199399 ∈ P := by
  by_contra absent
  push Not at absent
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have restricted : directedProfileOK special510463 (oddFourHigh1459Edge 131071)
      rowsWith499Cap = true :=
    directed_profile_of_restricting_edges rowsWith499Cap_checked (fun _ _ h => high1459_edge_to_11 h)
  have oldCharges := five_odd_four_refined_supplier_charges rowsChecked
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at rowsChecked (by decide) lo (by decide +kernel))
  have transfer {p q : ℕ} (different : q ∉ ({4999, 499, 997, 510463} : Finset ℕ))
      (old : abundance p * profileWeight commonRows p ≤ profileWeight commonRows q) :
      abundance p * profileWeight rowsWith499Cap p ≤ profileWeight rowsWith499Cap q := by
    rw [unchanged_weight_rowsWith499Cap different]
    have lower : profileWeight rowsWith499Cap p ≤ profileWeight commonRows p :=
      (weight_rowsWith499Cap_le_4999 p).trans (profileWeight_lowerSpecialCap_le (by decide +kernel) p)
    exact (mul_le_mul_of_nonneg_left lower (by unfold abundance; positivity)).trans old
  have supplierCharges : OddFourDeepChainSupplierCharges P rowsWith499Cap := by
    refine ⟨fun p hp div lo => transfer (by decide) (oldCharges.at8191 p hp div lo),
      ?_,
      fun p hp div lo => transfer (by decide) (oldCharges.at5119 p hp div lo),
      fun p hp div => transfer (by decide) (oldCharges.at127849 p hp div),
      fun p hp div => transfer (by decide) (oldCharges.at29179 p hp div)⟩
    intro p hp div _
    have options := five_odd_four_29179_4999_medium_supplier_cases
      prime balance no2mod3 no313 required hp div
    have lo : 63987199 ≤ p := by omega
    exact directed_profile_charge_at restricted (by decide) lo (by decide +kernel)
  have cap31981 : (1023392/1023390:ℚ)≤profileWeight rowsWith499Cap 31981 := by decide +kernel
  have link255847 : abundance 255847*profileWeight rowsWith499Cap 255847≤profileWeight rowsWith499Cap 31981 :=
    by decide +kernel
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight rowsWith499Cap p≤profileWeight rowsWith499Cap 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link255847
    · exact directed_profile_charge_at restricted (by decide) large
        ((show terminalFactor 1023391≤1023392/1023390 by norm_num [terminalFactor]).trans cap31981)
  have known997 := source997
  obtain ⟨s, hs, k, shift, _, floor⟩ := known997
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (_ : q∈P) (mem : q∈special510463)
      (outside : q∉oddFourDeepChainAt29179Special) (div : q∣p+1) :
      abundance p * profileWeight rowsWith499Cap p ≤ profileWeight rowsWith499Cap q := by
    simp only [special510463, Finset.mem_insert] at mem
    rcases mem with rfl | rfl | base
    · rcases five_odd_four_29179_997_medium_supplier_cases prime balance no2mod3 no313 required hp div
        with small | p199399 | rfl | large
      · have equal := unique 997 (prime _ p997).1 (by decide) (by decide) p hp s hs div ⟨k,shift⟩
        omega
      · exact (absent.2 (p199399 ▸ hp)).elim
      · decide +kernel
      · exact directed_profile_charge_at restricted (by decide) large (by decide +kernel)
    · have lower := five_odd_four_29179_510463_supplier_floor prime balance no2mod3 no313 required hp div
      exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
    · exact (outside base).elim
  exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    root_bound_with_499_cap prime balance odd a3 no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent.1 supplierCharges
    (five_odd_four_deep_chain_default_2539_charge restricted (by decide +kernel) (by decide +kernel)
      prime balance no2mod3 core) charge31981
    chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_six_more_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) :
    127849 ∈ P ∧ 199399 ∈ P ∧ 199999 ∈ P ∧ 204793 ∈ P ∧ 255847 ∈ P ∧ 524287 ∈ P := by
  have five := five_odd_four_29179_five_more_if_131071_absent prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent
  have sixth := (five_odd_four_29179_has_131071_or_199399 prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477).resolve_left absent
  exact ⟨five.1, sixth, five.2.1, five.2.2.1, five.2.2.2.1, five.2.2.2.2⟩

private abbrev special324991 := insert 324991 (insert 649981 oddFourDeepChainAt29179Special)
private abbrev entry649981 : ParentWeight := ⟨649981, 0, 20799392/20799390⟩
private abbrev entry324991 : ParentWeight := ⟨324991, 0, abundance 649981 * entry649981.cap⟩
private abbrev cap2539High := abundance 324991 * entry324991.cap
private abbrev cap127High := abundance 2539 * cap2539High
private abbrev rowsWith649981 := entry649981 :: rowsWith4999Cap
private abbrev rowsWith324991 := entry324991 :: rowsWith649981
private abbrev rowsWith2539Cap := lowerSpecialCap rowsWith324991 2539 cap2539High
private abbrev rowsWith127Cap := lowerSpecialCap rowsWith2539Cap 127 cap127High

set_option maxRecDepth 16000 in
private theorem rowsWith127Cap_checked :
    directedProfileOK special324991 (oddFourHigh1459Edge 11) rowsWith127Cap = true := by
  have widened : directedProfileOK special324991 (oddFourHigh1459Edge 11) rowsWith4999Cap = true :=
    directed_profile_of_more_special rowsWith4999Cap_checked
      (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have first : directedProfileOK special324991 (oddFourHigh1459Edge 11) rowsWith649981 = true :=
    directed_profile_cons_special widened (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have second : directedProfileOK special324991 (oddFourHigh1459Edge 11) rowsWith324991 = true :=
    directed_profile_cons_special first (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have third : directedProfileOK special324991 (oddFourHigh1459Edge 11) rowsWith2539Cap = true :=
    directed_profile_lower_special_cap second (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact directed_profile_lower_special_cap third (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem weight_rowsWith127Cap_le_4999 (p : ℕ) :
    profileWeight rowsWith127Cap p ≤ profileWeight rowsWith4999Cap p := calc
  _ ≤ profileWeight rowsWith2539Cap p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ profileWeight rowsWith324991 p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ profileWeight rowsWith649981 p := profileWeight_cons_le (by decide +kernel) p
  _ ≤ _ := profileWeight_cons_le (by decide +kernel) p

set_option maxRecDepth 16000 in
private theorem unchanged_weight_rowsWith127Cap {q : ℕ}
    (notChanged : q ∉ ({4999, 127, 2539, 324991, 649981} : Finset ℕ)) :
    profileWeight rowsWith127Cap q = profileWeight commonRows q := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at notChanged
  obtain ⟨q4999, q127, q2539, q324991, q649981⟩ := notChanged
  rw [show profileWeight rowsWith127Cap q = profileWeight rowsWith2539Cap q
      from profileWeight_lowerSpecialCap_ne q127,
    show profileWeight rowsWith2539Cap q = profileWeight rowsWith324991 q
      from profileWeight_lowerSpecialCap_ne q2539]
  change profileWeight (entry324991 :: entry649981 :: rowsWith4999Cap) q = profileWeight commonRows q
  rw [profileWeight_cons, if_neg (show entry324991.prime ≠ q from Ne.symm q324991),
    profileWeight_cons, if_neg (show entry649981.prime ≠ q from Ne.symm q649981)]
  exact profileWeight_lowerSpecialCap_ne q4999

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root_bound_with_127_cap {P : Finset ℕ} :
    OddFourHigh1459RootBound P rowsWith127Cap 131071 57600000 26 13 37
      (directedRootTailFactor 26 13) := by
  let old127 := abundance 127 * (20320000/20311839 : ℚ)
  let new127 := abundance 127 * cap127High
  have oldEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 7 0 =
      old127 := by
    rw [root_entry_weight (p:=127) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have newEntry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith127Cap 7 0 =
      new127 := by
    rw [root_entry_weight (p:=127) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  exact root_bound_after_4999_reweighting
    (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rowsWith127Cap_checked weight_rowsWith127Cap_le_4999
    (by decide : 7∈Finset.Icc 1 26) (by decide : 0∈Finset.range 13)
    oldEntry newEntry (by norm_num [old127, abundance])
    (by norm_num [new127, cap127High, cap2539High, entry324991, entry649981, abundance])
    (unchanged_weight_rowsWith127Cap (by decide))
    (by norm_num [factor131071, ratio4999, factor4999Before, factor4999After,
      old127, new127, cap127High, cap2539High, entry324991, entry649981, abundance])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_has_131071_or_126949 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    : 131071 ∈ P ∨ 126949 ∈ P := by
  by_contra absent
  push Not at absent
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have restricted : directedProfileOK special324991 (oddFourHigh1459Edge 131071)
      rowsWith127Cap = true :=
    directed_profile_of_restricting_edges rowsWith127Cap_checked (fun _ _ h => high1459_edge_to_11 h)
  have oldCharges := five_odd_four_refined_supplier_charges rowsChecked
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at rowsChecked (by decide) lo (by decide +kernel))
  have transfer {p q : ℕ} (different : q ∉ ({4999, 127, 2539, 324991, 649981} : Finset ℕ))
      (old : abundance p * profileWeight commonRows p ≤ profileWeight commonRows q) :
      abundance p * profileWeight rowsWith127Cap p ≤ profileWeight rowsWith127Cap q := by
    rw [unchanged_weight_rowsWith127Cap different]
    have lower : profileWeight rowsWith127Cap p ≤ profileWeight commonRows p :=
      (weight_rowsWith127Cap_le_4999 p).trans (profileWeight_lowerSpecialCap_le (by decide +kernel) p)
    exact (mul_le_mul_of_nonneg_left lower (by unfold abundance; positivity)).trans old
  have supplierCharges : OddFourDeepChainSupplierCharges P rowsWith127Cap := by
    refine ⟨fun p hp div lo => transfer (by decide) (oldCharges.at8191 p hp div lo),
      ?_,
      fun p hp div lo => transfer (by decide) (oldCharges.at5119 p hp div lo),
      fun p hp div => transfer (by decide) (oldCharges.at127849 p hp div),
      fun p hp div => transfer (by decide) (oldCharges.at29179 p hp div)⟩
    intro p hp div _
    have options := five_odd_four_29179_4999_medium_supplier_cases
      prime balance no2mod3 no313 required hp div
    have lo : 63987199 ≤ p := by omega
    exact directed_profile_charge_at restricted (by decide) lo (by decide +kernel)
  have cap31981 : (1023392/1023390:ℚ)≤profileWeight rowsWith127Cap 31981 := by decide +kernel
  have link255847 : abundance 255847*profileWeight rowsWith127Cap 255847≤profileWeight rowsWith127Cap 31981 :=
    by decide +kernel
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight rowsWith127Cap p≤profileWeight rowsWith127Cap 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link255847
    · exact directed_profile_charge_at restricted (by decide) large
        ((show terminalFactor 1023391≤1023392/1023390 by norm_num [terminalFactor]).trans cap31981)
  have charge2539 (p : ℕ) (hp : p∈P) (div : 2539∣p+1) (floor : 126949≤p) :
      abundance p*profileWeight rowsWith127Cap p≤profileWeight rowsWith127Cap 2539 := by
    rcases five_odd_four_29179_2539_medium_supplier_cases prime balance no2mod3 no313 required hp div
      with tooSmall | p126949 | rfl | large
    · omega
    · exact (absent.2 (p126949 ▸ hp)).elim
    · decide +kernel
    · exact directed_profile_charge_at restricted (by decide) large (by decide +kernel)
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (_ : q∈P) (mem : q∈special324991)
      (outside : q∉oddFourDeepChainAt29179Special) (div : q∣p+1) :
      abundance p * profileWeight rowsWith127Cap p ≤ profileWeight rowsWith127Cap q := by
    simp only [special324991, Finset.mem_insert] at mem
    rcases mem with rfl | rfl | base
    · rcases five_odd_four_29179_324991_medium_supplier_cases prime balance no2mod3 no313
        required hp div with rfl | large
      · decide +kernel
      · exact directed_profile_charge_at restricted (by decide) large (by decide +kernel)
    · have floor := five_odd_four_29179_649981_supplier_floor prime balance no2mod3 no313 required hp div
      exact directed_profile_charge_at restricted (by decide) floor (by decide +kernel)
    · exact (outside base).elim
  exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    root_bound_with_127_cap prime balance odd a3 no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent.1 supplierCharges
    charge2539 charge31981
    chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_least_exterior_prime_eq_126949_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) :
    126949 ∈ P \ oddFour29179RequiredSupport ∧
      ∀ q ∈ P \ oddFour29179RequiredSupport, 126949 ≤ q := by
  have present := (five_odd_four_29179_has_131071_or_126949 prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477).resolve_left absent
  obtain ⟨q, _, alternatives, least⟩ := five_odd_four_29179_least_exterior_prime_is_one_of_three
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477
  refine ⟨Finset.mem_sdiff.mpr ⟨present, by decide +kernel⟩, ?_⟩
  intro r hr
  have lower : 126949 ≤ q := by rcases alternatives with rfl | rfl | rfl <;> decide
  exact lower.trans (least r hr)

def oddFour29179LowSupportWithout131071 : Finset ℕ :=
  oddFour29179RequiredSupport ∪ {126949, 127849, 199399, 199999, 204793, 255847}

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_support_up_to_255847_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) :
    P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P) := by
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have p126949 := (five_odd_four_29179_has_131071_or_126949 prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477).resolve_left absent
  obtain ⟨p127849, p199399, p199999, p204793, p255847, _⟩ :=
    five_odd_four_29179_six_more_if_131071_absent prime balance odd a3 no2mod3 minimum emin
      four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
      source19477 absent
  have fixed : oddFour29179LowSupportWithout131071 ⊆ P := by
    intro p hp
    rcases Finset.mem_union.mp hp with core | exterior
    · exact required core
    · simp only [Finset.mem_insert, Finset.mem_singleton] at exterior
      rcases exterior with rfl | rfl | rfl | rfl | rfl | rfl
      · exact p126949
      · exact p127849
      · exact p199399
      · exact p199999
      · exact p204793
      · exact p255847
  have fixedSmall : ∀ p ∈ oddFour29179LowSupportWithout131071, p<255848 := by decide +kernel
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  apply Finset.ext
  intro p
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, small⟩
    rcases five_odd_four_29179_exterior_choices_up_to_255847 prime balance odd no2mod3 minimum emin
        fourDvd no313 required source997 source2539 source2557 source8191 source19477 hp small
      with base | exterior
    · exact Or.inl (Finset.mem_union.mpr (Or.inl base))
    · simp only [oddFour29179FirstExteriorChoices, Finset.mem_insert, Finset.mem_singleton] at exterior
      rcases exterior with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by decide +kernel)
      · exact Or.inl (by decide +kernel)
      · exact (absent hp).elim
      · exact Or.inr ⟨rfl, hp⟩
      · exact Or.inl (by decide +kernel)
      · exact Or.inl (by decide +kernel)
      · exact Or.inl (by decide +kernel)
      · exact Or.inl (by decide +kernel)
  · rintro (known | ⟨rfl, hp⟩)
    · exact ⟨fixed known, fixedSmall p known⟩
    · exact ⟨hp, by decide⟩

private theorem prod_bound_with_selected_factors {α : Type} [DecidableEq α]
    {coordinates selected : Finset α} {old new : α → ℚ} (subset : selected ⊆ coordinates)
    (oldPositive : ∀ v∈coordinates, 0 < old v) (newNonnegative : ∀ v∈coordinates, 0 ≤ new v)
    (pointwise : ∀ v∈coordinates, new v ≤ old v) :
    (∏ v∈coordinates, new v) ≤ (∏ v∈coordinates, old v) / (∏ v∈selected, old v) *
      (∏ v∈selected, new v) := by
  have denominatorPositive : 0 < ∏ v∈selected, old v :=
    Finset.prod_pos fun v hv => oldPositive v (subset hv)
  have selectedNonnegative : 0 ≤ ∏ v∈selected, new v :=
    Finset.prod_nonneg fun v hv => newNonnegative v (subset hv)
  have oldSplit : (∏ v∈coordinates \ selected, old v) * (∏ v∈selected, old v) =
      ∏ v∈coordinates, old v := Finset.prod_sdiff subset
  calc
    _ = (∏ v∈coordinates \ selected, new v) * (∏ v∈selected, new v) :=
      (Finset.prod_sdiff subset).symm
    _ ≤ (∏ v∈coordinates \ selected, old v) * (∏ v∈selected, new v) :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod (fun v hv => newNonnegative v (Finset.mem_sdiff.mp hv).1)
          (fun v hv => pointwise v (Finset.mem_sdiff.mp hv).1)) selectedNonnegative
    _ = _ := by
      rw [← oldSplit, mul_div_cancel_right₀ _ denominatorPositive.ne']

abbrev rectangle29179 := Finset.Icc 1 26 ×ˢ Finset.range 13

private theorem root_rectangle_bound_with_selected_factors
    {special : Finset ℕ} {rows : List ParentWeight} {keep : ℕ → Bool}
    {selected : Finset (ℕ × ℕ)} (subset : selected ⊆ rectangle29179)
    (specialContains : oddFourDeepChainAt29179Special ⊆ special)
    (checked : directedProfileOK special (oddFourHigh1459Edge 11) rows = true)
    (weight : ∀ p, profileWeight rows p ≤ profileWeight rowsWith4999Cap p)
    (restricts : ∀ p, keep p = true → keepWithout131071 p = true) :
    directedRootRectangleSizedAt 26 13 57600000 keep rows ≤
      directedRootRectangleSizedAt 26 13 57600000 keepWithout131071 rowsWith4999Cap /
        (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap v.1 v.2) *
        (∏ v∈selected, directedRootFilteredFactorAt 57600000 keep rows v.1 v.2) := by
  let old (v : ℕ × ℕ) := directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap v.1 v.2
  let new (v : ℕ × ℕ) := directedRootFilteredFactorAt 57600000 keep rows v.1 v.2
  have oldChecked := directed_profile_of_more_special rowsWith4999Cap_checked specialContains
  have oldOne (v : ℕ × ℕ) : 1 ≤ old v := directed_root_filtered_factor_at_one
    (by decide : 2≤57600000) (directed_profile_ranges oldChecked) keepWithout131071 _ _
  have newOne (v : ℕ × ℕ) : 1 ≤ new v := directed_root_filtered_factor_at_one
    (by decide : 2≤57600000) (directed_profile_ranges checked) keep _ _
  have entryBound (v : ℕ × ℕ) : new v ≤ old v := by
    by_cases active : keep (2^v.1*5^v.2-1) = true
    · simp only [new, old, directedRootFilteredFactorAt, if_pos active, if_pos (restricts _ active)]
      unfold directedRootFactorAt
      dsimp only
      split_ifs <;> try exact le_rfl
      exact mul_le_mul_of_nonneg_left (weight _) (by unfold abundance; positivity)
    · simpa only [new, directedRootFilteredFactorAt, if_neg active] using oldOne v
  have newProduct : directedRootRectangleSizedAt 26 13 57600000 keep rows =
      ∏ v∈rectangle29179, new v := (Finset.prod_product _ _ new).symm
  have oldProduct : directedRootRectangleSizedAt 26 13 57600000 keepWithout131071 rowsWith4999Cap =
      ∏ v∈rectangle29179, old v := (Finset.prod_product _ _ old).symm
  rw [newProduct, oldProduct]
  exact prod_bound_with_selected_factors subset
    (fun v _ => zero_lt_one.trans_le (oldOne v)) (fun v _ => zero_le_one.trans (newOne v))
    (fun v _ => entryBound v)

abbrev highRootFilter (excluded : Finset ℕ) (p : ℕ) :=
  keepWithout131071 p && decide (p ∉ excluded)

private theorem highRootFilter_restricts (excluded : Finset ℕ) (p : ℕ)
    (h : highRootFilter excluded p = true) : keepWithout131071 p = true := by
  simp only [highRootFilter, Bool.and_eq_true] at h
  exact h.1

private theorem highRootFilter_retains {P excluded : Finset ℕ} (absent : ∀ p∈excluded, p∉P)
    (p : ℕ) (hp : p∈P) (kept : keepWithout131071 p = true) :
    highRootFilter excluded p = true := by
  simp only [highRootFilter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨kept, fun h => absent p h hp⟩

private theorem reweighted_rectangle_bound {special excluded : Finset ℕ}
    {rows : List ParentWeight} {selected : Finset (ℕ × ℕ)} {oldProduct newProduct : ℚ}
    (specialContains : oddFourDeepChainAt29179Special ⊆ special)
    (checked : directedProfileOK special (oddFourHigh1459Edge 11) rows = true)
    (weight : ∀ p, profileWeight rows p ≤ profileWeight rowsWith4999Cap p)
    (subset : selected ⊆ rectangle29179)
    (oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = oldProduct)
    (newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter excluded)
      rows v.1 v.2) = newProduct)
    (oldPositive : 0 < oldProduct) (newNonnegative : 0 ≤ newProduct) :
    directedRootRectangleSizedAt 26 13 57600000 (highRootFilter excluded) rows ≤
      rootCaps.prod / factor131071 * (ratio4999 * (newProduct/oldProduct)) := by
  have comparison := root_rectangle_bound_with_selected_factors subset specialContains checked weight
    (highRootFilter_restricts excluded)
  rw [oldSelected, newSelected] at comparison
  calc
    _ ≤ rootCaps.prod / factor131071 * ratio4999 / oldProduct * newProduct :=
      comparison.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right rectangle_with_4999_reweighted oldPositive.le) newNonnegative)
    _ = _ := by ring

private theorem root_reweighting_nonnegative {oldProduct newProduct : ℚ}
    (oldPositive : 0 < oldProduct) (newNonnegative : 0 ≤ newProduct) :
    0 ≤ ratio4999 * (newProduct/oldProduct) :=
  mul_nonneg (by norm_num [ratio4999, factor4999Before, factor4999After, abundance])
    (div_nonneg newNonnegative oldPositive.le)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem reweighted_root_bound_with_filter {P special excluded : Finset ℕ}
    {rows : List ParentWeight} {selected : Finset (ℕ × ℕ)} {oldProduct newProduct : ℚ}
    (absent : ∀ p∈excluded, p∉P)
    (specialContains : oddFourDeepChainAt29179Special ⊆ special)
    (checked : directedProfileOK special (oddFourHigh1459Edge 11) rows = true)
    (weight : ∀ p, profileWeight rows p ≤ profileWeight rowsWith4999Cap p)
    (three : profileWeight rows 3 = profileWeight commonRows 3)
    (subset : selected ⊆ rectangle29179)
    (oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = oldProduct)
    (newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter excluded)
      rows v.1 v.2) = newProduct)
    (oldPositive : 0 < oldProduct) (newNonnegative : 0 ≤ newProduct)
    (margin : (20000221/10000000 : ℚ) / factor131071 * (ratio4999 * (newProduct/oldProduct)) < 2) :
    OddFourHigh1459RootBound P rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) := by
  exact root_bound_of_reweighting_with_filter (highRootFilter_retains absent) three
    (reweighted_rectangle_bound specialContains checked weight subset oldSelected newSelected oldPositive newNonnegative)
    (root_reweighting_nonnegative oldPositive newNonnegative) margin

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 512 in
private theorem reweighted_root_bound_with_tail {P special excluded : Finset ℕ} {iMax jCount : ℕ}
    {rows : List ParentWeight} {selected : Finset (ℕ × ℕ)} {oldProduct newProduct upper reduction : ℚ}
    (absent : ∀ p∈excluded, p∉P)
    (specialContains : oddFourDeepChainAt29179Special ⊆ special)
    (checked : directedProfileOK special (oddFourHigh1459Edge 11) rows = true)
    (weight : ∀ p, profileWeight rows p ≤ profileWeight rowsWith4999Cap p)
    (three : profileWeight rows 3 = profileWeight commonRows 3)
    (subset : selected ⊆ rectangle29179)
    (oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = oldProduct)
    (newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter excluded)
      rows v.1 v.2) = newProduct)
    (oldPositive : 0 < oldProduct) (newNonnegative : 0 ≤ newProduct)
    (baseline : fullRootBound ≤ upper) (reductionNonnegative : 0≤reduction)
    (extension : directedRootRectangleSizedAt iMax jCount 57600000 (highRootFilter excluded) rows *
        directedRootTailFactor iMax jCount ≤
      directedRootRectangleSizedAt 26 13 57600000 (highRootFilter excluded) rows *
        directedRootTailFactor 26 13 * reduction)
    (margin : upper / factor131071 * (ratio4999 * (newProduct/oldProduct)) * reduction < 2) :
    OddFourHigh1459RootBound P rows 131071 57600000 iMax jCount 37 (directedRootTailFactor iMax jCount) := by
  let keep := highRootFilter excluded
  let ratio := ratio4999 * (newProduct/oldProduct)
  have rectangle : directedRootRectangleSizedAt 26 13 57600000 keep rows ≤
      rootCaps.prod / factor131071 * ratio :=
    reweighted_rectangle_bound specialContains checked weight subset oldSelected newSelected oldPositive newNonnegative
  have withTail : directedRootRectangleSizedAt iMax jCount 57600000 keep rows * directedRootTailFactor iMax jCount ≤
      (rootCaps.prod / factor131071 * ratio) * directedRootTailFactor 26 13 * reduction :=
    extension.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right rectangle (by decide +kernel)) reductionNonnegative)
  refine ⟨keep, highRootFilter_retains absent, ?_⟩
  rw [three]
  calc
    _ = (1+1/(2:ℚ)^37)*(1+1/(5:ℚ)^284) * ((abundance 3*profileWeight commonRows 3)*
        (directedRootRectangleSizedAt iMax jCount 57600000 keep rows * directedRootTailFactor iMax jCount)) := by ring
    _ ≤ (1+1/(2:ℚ)^37)*(1+1/(5:ℚ)^284) * ((abundance 3*profileWeight commonRows 3)*
        ((rootCaps.prod / factor131071 * ratio) * directedRootTailFactor 26 13 * reduction)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left withTail (by decide +kernel)) (by positivity)
    _ = fullRootBound / factor131071 * ratio * reduction := by unfold fullRootBound; ring
    _ ≤ upper / factor131071 * ratio * reduction :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right baseline (by norm_num [factor131071, abundance]))
        (root_reweighting_nonnegative oldPositive newNonnegative)) reductionNonnegative
    _ < 2 := margin

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 512 in
/-- Retain the same factor reweighting and include rows 27 and 28 before applying the tail bound. -/
theorem reweighted_root_bound_with_extended_rectangle {P special excluded : Finset ℕ}
    {rows : List ParentWeight} {selected : Finset (ℕ × ℕ)} {oldProduct newProduct : ℚ}
    (absent : ∀ p∈excluded, p∉P)
    (specialContains : oddFourDeepChainAt29179Special ⊆ special)
    (checked : directedProfileOK special (oddFourHigh1459Edge 11) rows = true)
    (weight : ∀ p, profileWeight rows p ≤ profileWeight rowsWith4999Cap p)
    (three : profileWeight rows 3 = profileWeight commonRows 3)
    (subset : selected ⊆ rectangle29179)
    (oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = oldProduct)
    (newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter excluded)
      rows v.1 v.2) = newProduct)
    (oldPositive : 0 < oldProduct) (newNonnegative : 0 ≤ newProduct)
    (margin : (20000221/10000000 : ℚ) / factor131071 *
      (ratio4999 * (newProduct/oldProduct)) * (999999975/1000000000 : ℚ) < 2) :
    OddFourHigh1459RootBound P rows 131071 57600000 28 13 37 (directedRootTailFactor 28 13) :=
  reweighted_root_bound_with_tail absent specialContains checked weight three subset
    oldSelected newSelected oldPositive newNonnegative fullRootBound_le (by norm_num)
    (directed_root_29179_tail_with_two_more_rows checked (highRootFilter excluded)) margin

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem fullRootBound_tighter : fullRootBound ≤ (200002208862/100000000000 : ℚ) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 512 in
/-- Include the 32-by-14 rectangle after removing its certified composites. -/
theorem reweighted_root_bound_with_larger_rectangle {P special excluded : Finset ℕ}
    {rows : List ParentWeight} {selected : Finset (ℕ × ℕ)} {oldProduct newProduct : ℚ}
    (absent : ∀ p∈excluded, p∉P)
    (specialContains : oddFourDeepChainAt29179Special ⊆ special)
    (checked : directedProfileOK special (oddFourHigh1459Edge 11) rows = true)
    (weight : ∀ p, profileWeight rows p ≤ profileWeight rowsWith4999Cap p)
    (three : profileWeight rows 3 = profileWeight commonRows 3)
    (subset : selected ⊆ rectangle29179)
    (oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = oldProduct)
    (newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter excluded)
      rows v.1 v.2) = newProduct)
    (oldPositive : 0 < oldProduct) (newNonnegative : 0 ≤ newProduct)
    (skips : oddFour29179ExtendedRootComposites ⊆ excluded)
    (margin : (200002208862/100000000000 : ℚ) / factor131071 *
      (ratio4999 * (newProduct/oldProduct)) * (999999963/1000000000 : ℚ) < 2) :
    OddFourHigh1459RootBound P rows 131071 57600000 32 14 37 (directedRootTailFactor 32 14) := by
  apply reweighted_root_bound_with_tail absent specialContains checked weight three subset
    oldSelected newSelected oldPositive newNonnegative fullRootBound_tighter (by norm_num) ?_ margin
  apply directed_root_29179_larger_rectangle checked
  intro p hp
  simp [highRootFilter, skips hp]

private abbrev factor799999 := abundance 799999 * (29599963/29599962 : ℚ)
private abbrev factor1249999 := abundance 1249999 * (29999976/29999963 : ℚ)
private abbrev factor1310719 := abundance 1310719 * (7864314/7864313 : ℚ)

set_option maxRecDepth 16000 in
private theorem factor799999_in_4999_profile :
    directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 8 5 = factor799999 := by
  rw [root_entry_weight (p:=799999) (by decide) (by decide) (by decide) (by norm_num)
    (by decide +kernel)]
  rfl

set_option maxRecDepth 16000 in
private theorem factor1249999_in_4999_profile :
    directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 4 7 = factor1249999 := by
  rw [root_entry_weight (p:=1249999) (by decide) (by decide) (by decide) (by norm_num)
    (by decide +kernel)]
  rfl

set_option maxRecDepth 16000 in
private theorem factor1310719_in_4999_profile :
    directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 18 1 = factor1310719 := by
  rw [root_entry_weight (p:=1310719) (by decide) (by decide) (by decide) (by norm_num)
    (by decide +kernel)]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root_bound_without_three_large_roots {P : Finset ℕ}
    (no799999 : 799999 ∉ P) (no1249999 : 1249999 ∉ P) (no1310719 : 1310719 ∉ P) :
    OddFourHigh1459RootBound P rowsWith4999Cap 131071 57600000 26 13 37
      (directedRootTailFactor 26 13) := by
  let removed : Finset ℕ := {799999, 1249999, 1310719}
  let selected : Finset (ℕ × ℕ) := {(8,5), (4,7), (18,1)}
  have absent : ∀ p∈removed, p∉P := by
    intro p h
    simp only [removed, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact no799999
    · exact no1249999
    · exact no1310719
  have oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = factor799999 * (factor1249999 * factor1310719) := by
    change (∏ v∈({(8,5), (4,7), (18,1)} : Finset (ℕ × ℕ)),
      directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap v.1 v.2) = _
    rw [Finset.prod_insert (by decide : (8,5) ∉ ({(4,7), (18,1)} : Finset (ℕ × ℕ))),
      Finset.prod_insert (by decide : (4,7) ∉ ({(18,1)} : Finset (ℕ × ℕ))), Finset.prod_singleton,
      factor799999_in_4999_profile, factor1249999_in_4999_profile, factor1310719_in_4999_profile]
  have newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter removed)
      rowsWith4999Cap v.1 v.2) = 1 := by
    apply Finset.prod_eq_one
    intro v hv
    simp only [selected, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide +kernel
  exact reweighted_root_bound_with_filter absent (fun _ h => h) rowsWith4999Cap_checked
    (fun _ => le_rfl) (by decide +kernel) (by decide : selected ⊆ rectangle29179)
    oldSelected newSelected (by norm_num [factor799999, factor1249999, factor1310719, abundance])
    zero_le_one (by norm_num [factor131071, ratio4999, factor4999Before, factor4999After,
      factor799999, factor1249999, factor1310719, abundance])

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_one_of_three_large_roots_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) : 799999 ∈ P ∨ 1249999 ∈ P ∨ 1310719 ∈ P := by
  by_contra noRoots
  push Not at noRoots
  exact excludes_using_4999_profile_29179 prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent
    (root_bound_without_three_large_roots noRoots.1 noRoots.2.1 noRoots.2.2)

private abbrev special1993998191 := insert 997 (insert 199399 oddFourDeepChainAt29179Special)
private abbrev cap8191Without163819 := abundance 262111 * (8387552/8387535 : ℚ)
private abbrev cap199399Certain : ℚ := 398798000/398797998
private abbrev cap997Certain := abundance 199399 * cap199399Certain
private abbrev cap499Certain := abundance 997 * cap997Certain
private abbrev rowsWith8191ShortCap := lowerSpecialCap rowsWith4999Cap 8191 cap8191Without163819
private abbrev rowsWith199399Cap := lowerSpecialCap rowsWith8191ShortCap 199399 cap199399Certain
private abbrev rowsWith997CertainCap := lowerSpecialCap rowsWith199399Cap 997 cap997Certain
private abbrev rowsWith499CertainCap := lowerSpecialCap rowsWith997CertainCap 499 cap499Certain

private theorem special1993998191_contains_base :
    oddFourDeepChainAt29179Special ⊆ special1993998191 :=
  fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)

set_option maxRecDepth 16000 in
private theorem rowsWith499CertainCap_checked :
    directedProfileOK special1993998191 (oddFourHigh1459Edge 11) rowsWith499CertainCap = true := by
  have widened := directed_profile_of_more_special rowsWith4999Cap_checked special1993998191_contains_base
  have first : directedProfileOK special1993998191 (oddFourHigh1459Edge 11) rowsWith8191ShortCap = true :=
    directed_profile_lower_special_cap widened (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have second : directedProfileOK special1993998191 (oddFourHigh1459Edge 11) rowsWith199399Cap = true :=
    directed_profile_lower_special_cap first (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have third : directedProfileOK special1993998191 (oddFourHigh1459Edge 11) rowsWith997CertainCap = true :=
    directed_profile_lower_special_cap second (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact directed_profile_lower_special_cap third (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem weight_rowsWith499CertainCap_le_4999 (p : ℕ) :
    profileWeight rowsWith499CertainCap p ≤ profileWeight rowsWith4999Cap p := calc
  _ ≤ profileWeight rowsWith997CertainCap p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ profileWeight rowsWith199399Cap p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ profileWeight rowsWith8191ShortCap p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ _ := profileWeight_lowerSpecialCap_le (by decide +kernel) p

set_option maxRecDepth 16000 in
private theorem unchanged_weight_rowsWith499CertainCap {q : ℕ}
    (notChanged : q ∉ ({4999, 499, 997, 199399, 8191} : Finset ℕ)) :
    profileWeight rowsWith499CertainCap q = profileWeight commonRows q := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at notChanged
  obtain ⟨q4999, q499, q997, q199399, q8191⟩ := notChanged
  rw [show profileWeight rowsWith499CertainCap q = profileWeight rowsWith997CertainCap q
      from profileWeight_lowerSpecialCap_ne q499,
    show profileWeight rowsWith997CertainCap q = profileWeight rowsWith199399Cap q
      from profileWeight_lowerSpecialCap_ne q997,
    show profileWeight rowsWith199399Cap q = profileWeight rowsWith8191ShortCap q
      from profileWeight_lowerSpecialCap_ne q199399,
    show profileWeight rowsWith8191ShortCap q = profileWeight rowsWith4999Cap q
      from profileWeight_lowerSpecialCap_ne q8191]
  exact profileWeight_lowerSpecialCap_ne q4999

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root_bound_without_two_large_roots {P : Finset ℕ}
    (no799999 : 799999 ∉ P) (no1249999 : 1249999 ∉ P) :
    OddFourHigh1459RootBound P rowsWith499CertainCap 131071 57600000 26 13 37
      (directedRootTailFactor 26 13) := by
  let removed : Finset ℕ := {799999, 1249999}
  let selected : Finset (ℕ × ℕ) := {(8,5), (4,7), (13,0), (2,3)}
  let old8191 := abundance 8191 * (1630009/1629999 : ℚ)
  let new8191 := abundance 8191 * cap8191Without163819
  let old499 := abundance 499 * (14471000/14456427 : ℚ)
  let new499 := abundance 499 * cap499Certain
  have absent : ∀ p∈removed, p∉P := by
    intro p h
    simp only [removed, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact no799999
    · exact no1249999
  have old8191Entry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 13 0 =
      old8191 := by
    rw [root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have old499Entry : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 2 3 =
      old499 := by
    rw [root_entry_weight (p:=499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have new8191Entry : directedRootFilteredFactorAt 57600000 (highRootFilter removed)
      rowsWith499CertainCap 13 0 = new8191 := by
    rw [root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have new499Entry : directedRootFilteredFactorAt 57600000 (highRootFilter removed)
      rowsWith499CertainCap 2 3 = new499 := by
    rw [root_entry_weight (p:=499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)]
    rfl
  have no799999Entry : directedRootFilteredFactorAt 57600000 (highRootFilter removed)
      rowsWith499CertainCap 8 5 = 1 := by decide +kernel
  have no1249999Entry : directedRootFilteredFactorAt 57600000 (highRootFilter removed)
      rowsWith499CertainCap 4 7 = 1 := by decide +kernel
  have step1 : (8,5) ∉ ({(4,7), (13,0), (2,3)} : Finset (ℕ × ℕ)) := by decide
  have step2 : (4,7) ∉ ({(13,0), (2,3)} : Finset (ℕ × ℕ)) := by decide
  have step3 : (13,0) ∉ ({(2,3)} : Finset (ℕ × ℕ)) := by decide
  have oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = factor799999 * (factor1249999 * (old8191 * old499)) := by
    change (∏ v∈({(8,5), (4,7), (13,0), (2,3)} : Finset (ℕ × ℕ)),
      directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap v.1 v.2) = _
    rw [Finset.prod_insert step1, Finset.prod_insert step2, Finset.prod_insert step3,
      Finset.prod_singleton, factor799999_in_4999_profile, factor1249999_in_4999_profile,
      old8191Entry, old499Entry]
  have newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter removed)
      rowsWith499CertainCap v.1 v.2) = new8191 * new499 := by
    change (∏ v∈({(8,5), (4,7), (13,0), (2,3)} : Finset (ℕ × ℕ)),
      directedRootFilteredFactorAt 57600000 (highRootFilter removed) rowsWith499CertainCap v.1 v.2) = _
    rw [Finset.prod_insert step1, Finset.prod_insert step2, Finset.prod_insert step3,
      Finset.prod_singleton, no799999Entry, no1249999Entry, new8191Entry, new499Entry, one_mul, one_mul]
  exact reweighted_root_bound_with_filter absent special1993998191_contains_base
    rowsWith499CertainCap_checked weight_rowsWith499CertainCap_le_4999
    (unchanged_weight_rowsWith499CertainCap (by decide)) (by decide : selected ⊆ rectangle29179)
    oldSelected newSelected (by norm_num [factor799999, factor1249999, old8191, old499, abundance])
    (by norm_num [new8191, new499, cap8191Without163819, cap499Certain, cap997Certain, cap199399Certain,
      abundance])
    (by norm_num [factor131071, ratio4999, factor4999Before, factor4999After, factor799999, factor1249999,
      old8191, old499, new8191, new499, cap8191Without163819, cap499Certain, cap997Certain,
      cap199399Certain, abundance])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_two_large_roots_if_131071_and_163819_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) (no163819 : 163819 ∉ P) : 799999 ∈ P ∨ 1249999 ∈ P := by
  by_contra noRoots
  push Not at noRoots
  have cap31981 : (1023392/1023390:ℚ)≤profileWeight rowsWith499CertainCap 31981 := by decide +kernel
  have link255847 : abundance 255847*profileWeight rowsWith499CertainCap 255847≤profileWeight rowsWith499CertainCap 31981 :=
    by decide +kernel
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have restricted : directedProfileOK special1993998191 (oddFourHigh1459Edge 131071)
      rowsWith499CertainCap = true :=
    directed_profile_of_restricting_edges rowsWith499CertainCap_checked (fun _ _ h => high1459_edge_to_11 h)
  have oldCharges := five_odd_four_refined_supplier_charges rowsChecked
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at rowsChecked (by decide) lo (by decide +kernel))
  have transfer {p q : ℕ} (different : q ∉ ({4999, 499, 997, 199399, 8191} : Finset ℕ))
      (old : abundance p * profileWeight commonRows p ≤ profileWeight commonRows q) :
      abundance p * profileWeight rowsWith499CertainCap p ≤ profileWeight rowsWith499CertainCap q := by
    rw [unchanged_weight_rowsWith499CertainCap different]
    have lower : profileWeight rowsWith499CertainCap p ≤ profileWeight commonRows p :=
      (weight_rowsWith499CertainCap_le_4999 p).trans
        (profileWeight_lowerSpecialCap_le (by decide +kernel) p)
    exact (mul_le_mul_of_nonneg_left lower (by unfold abundance; positivity)).trans old
  have supplierCharges : OddFourDeepChainSupplierCharges P rowsWith499CertainCap := by
    refine ⟨?_, ?_,
      fun p hp div lo => transfer (by decide) (oldCharges.at5119 p hp div lo),
      fun p hp div => transfer (by decide) (oldCharges.at127849 p hp div),
      fun p hp div => transfer (by decide) (oldCharges.at29179 p hp div)⟩
    · intro p hp div lo
      rcases five_odd_four_8191_refined_high_supplier_cases prime balance no2mod3 core hp div lo
        with rfl | large
      · exact (no163819 hp).elim
      · rcases five_odd_four_8191_after_163819_cases prime balance no2mod3 core hp div large
          with rfl | tail
        · decide +kernel
        · exact directed_profile_charge_at restricted (by decide) tail (by decide +kernel)
    · intro p hp div _
      have options := five_odd_four_29179_4999_medium_supplier_cases prime balance no2mod3 no313
        required hp div
      have lo : 63987199 ≤ p := by omega
      exact directed_profile_charge_at restricted (by decide) lo (by decide +kernel)
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight rowsWith499CertainCap p≤profileWeight rowsWith499CertainCap 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link255847
    · exact directed_profile_charge_at restricted (by decide) large
        ((show terminalFactor 1023391≤1023392/1023390 by norm_num [terminalFactor]).trans cap31981)
  have p199399 := (five_odd_four_29179_six_more_if_131071_absent prime balance odd a3 no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 source19477 absent).2.1
  obtain ⟨r, hr, rd, rfloor⟩ := five_odd_four_199399_has_supplier_at_least_398797999 prime balance
    odd no2mod3 minimum emin four core no313 p997 p199399
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (_ : q∈P) (mem : q∈special1993998191)
      (outside : q∉oddFourDeepChainAt29179Special) (div : q∣p+1) :
      abundance p * profileWeight rowsWith499CertainCap p ≤ profileWeight rowsWith499CertainCap q := by
    simp only [special1993998191, Finset.mem_insert] at mem
    rcases mem with rfl | rfl | base
    · rw [unique 997 (prime _ p997).1 (by decide) (by decide) p hp 199399 p199399 div (by decide)]
      decide +kernel
    · have lo : 398797999 ≤ p := by
        rwa [unique 199399 (prime _ p199399).1 (by decide) (by decide) p hp r hr div rd]
      exact directed_profile_charge_at restricted (by decide) lo (by decide +kernel)
    · exact (outside base).elim
  exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    (root_bound_without_two_large_roots noRoots.1 noRoots.2) prime balance odd a3 no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent supplierCharges
    (five_odd_four_deep_chain_default_2539_charge restricted (by decide +kernel) (by decide +kernel)
      prime balance no2mod3 core) charge31981
    chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_large_root_alternatives_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) :
    799999 ∈ P ∨ 1249999 ∈ P ∨ (163819 ∈ P ∧ 1310719 ∈ P) := by
  by_cases has799999 : 799999 ∈ P
  · exact Or.inl has799999
  by_cases has1249999 : 1249999 ∈ P
  · exact Or.inr (Or.inl has1249999)
  refine Or.inr (Or.inr ⟨?_, ?_⟩)
  · by_contra no163819
    have options := five_odd_four_29179_two_large_roots_if_131071_and_163819_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477 absent no163819
    exact has1249999 (options.resolve_left has799999)
  · have options := five_odd_four_29179_one_of_three_large_roots_if_131071_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477 absent
    exact (options.resolve_left has799999).resolve_left has1249999

end Erdos1052.ForcedCore
