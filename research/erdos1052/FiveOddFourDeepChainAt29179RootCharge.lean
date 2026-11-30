import research.erdos1052.FiveOddFourDeepChainAt29179ExteriorPair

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

private theorem windowValue_le_of_weights_le {w w' : ℕ → ℚ}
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

private theorem root_entry_weight {rows : List ParentWeight} {i j p : ℕ} {keep : ℕ → Bool}
    (formula : 2^i*5^j-1 = p) (odd : Odd (i+j)) (small : p ≤ 57600000)
    (prime : Nat.Prime p) (retained : keep p = true) :
    directedRootFilteredFactorAt 57600000 keep rows i j = abundance p * profileWeight rows p := by
  simp only [directedRootFilteredFactorAt, directedRootFactorAt, formula, retained, if_true,
    if_pos odd, if_pos small, if_pos prime]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem directed_profile_of_more_special
    {special larger : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true) (subset : special ⊆ larger) :
    directedProfileOK larger edge rows = true := by
  apply List.all_eq_true.mpr
  intro row mem
  have old := of_decide_eq_true (List.all_eq_true.mp checked row mem)
  exact decide_eq_true ⟨old.1, old.2.1, fun ordinary => old.2.2 (fun h => ordinary (subset h))⟩

private abbrev keepWithout131071 := oddFourHigh1459KeepAt 131071 57600000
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
  have aLower := five_odd_four_core_binary_exponent_at_least_37
    (by omega : 0<a) prime balance core
  have slotCap : ∀ s∈oddFourHigh1459Slots,
      abundance s.2*profileWeight rowsWith4999Cap s.2≤profileWeight rowsWith4999Cap s.1 := by decide +kernel
  have cap2557 : (526742/526740:ℚ)≤profileWeight rowsWith4999Cap 2557 := by decide +kernel
  have cap2539 : (20312000/20311839:ℚ)≤profileWeight rowsWith4999Cap 2539 := by decide +kernel
  have cap126949 : (40623680/40623678:ℚ)≤profileWeight rowsWith4999Cap 126949 := by decide +kernel
  have cap163819 : (65199962/65199960:ℚ)≤profileWeight rowsWith4999Cap 163819 := by decide +kernel
  have cap19477 : (12192602/12192600:ℚ)≤profileWeight rowsWith4999Cap 19477 := by decide +kernel
  have cap389539 : (49860992/49860990:ℚ)≤profileWeight rowsWith4999Cap 389539 := by decide +kernel
  have cap49957 : (25577984/25577982:ℚ)≤profileWeight rowsWith4999Cap 49957 := by decide +kernel
  have cap255847 : (92616614/92616612:ℚ)≤profileWeight rowsWith4999Cap 255847 := by decide +kernel
  have cap623263 : (4986104/4986102:ℚ)≤profileWeight rowsWith4999Cap 623263 := by decide +kernel
  have cap62497 : (4999760/4999758:ℚ)≤profileWeight rowsWith4999Cap 62497 := by decide +kernel
  have cap1249939 : (182491094/182491092:ℚ)≤profileWeight rowsWith4999Cap 1249939 := by decide +kernel
  have cap9999511 : (319984352/319984350:ℚ)≤profileWeight rowsWith4999Cap 9999511 := by decide +kernel
  have cap2497849 : (304737578/304737576:ℚ)≤profileWeight rowsWith4999Cap 2497849 := by decide +kernel
  have cap31981 : (1023392/1023390:ℚ)≤profileWeight rowsWith4999Cap 31981 := by decide +kernel
  have cap262111 : (13105550/13105548:ℚ)≤profileWeight rowsWith4999Cap 262111 := by decide +kernel
  have cap524221 : (16775072/16775070:ℚ)≤profileWeight rowsWith4999Cap 524221 := by decide +kernel
  have cap2620927 : (20967416/20967414:ℚ)≤profileWeight rowsWith4999Cap 2620927 := by decide +kernel
  have cap5408917 : (108178340/108178338:ℚ)≤profileWeight rowsWith4999Cap 5408917 := by decide +kernel
  have link127849 : abundance 127849*profileWeight rowsWith4999Cap 127849≤profileWeight rowsWith4999Cap 2557 :=
    by decide +kernel
  have link126949 : abundance 126949*profileWeight rowsWith4999Cap 126949≤profileWeight rowsWith4999Cap 2539 :=
    by decide +kernel
  have link2557 : abundance 2557*profileWeight rowsWith4999Cap 2557≤profileWeight rowsWith4999Cap 1279 :=
    by decide +kernel
  have link2539 : abundance 2539*profileWeight rowsWith4999Cap 2539≤profileWeight rowsWith4999Cap 127 :=
    by decide +kernel
  have link9739 : abundance 9739*profileWeight rowsWith4999Cap 9739≤profileWeight rowsWith4999Cap 487 :=
    by decide +kernel
  have link19477 : abundance 19477*profileWeight rowsWith4999Cap 19477≤profileWeight rowsWith4999Cap 9739 :=
    by decide +kernel
  have link24979 : abundance 24979*profileWeight rowsWith4999Cap 24979≤profileWeight rowsWith4999Cap 1249 :=
    by decide +kernel
  have link15991 : abundance 15991*profileWeight rowsWith4999Cap 15991≤profileWeight rowsWith4999Cap 1999 :=
    by decide +kernel
  have link31981 : abundance 31981*profileWeight rowsWith4999Cap 31981≤profileWeight rowsWith4999Cap 15991 :=
    by decide +kernel
  have link49957 : abundance 49957*profileWeight rowsWith4999Cap 49957≤profileWeight rowsWith4999Cap 24979 :=
    by decide +kernel
  have link389539 : abundance 389539*profileWeight rowsWith4999Cap 389539≤profileWeight rowsWith4999Cap 19477 :=
    by decide +kernel
  have link623263 : abundance 623263*profileWeight rowsWith4999Cap 623263≤profileWeight rowsWith4999Cap 19477 :=
    by decide +kernel
  have link62497 : abundance 62497*profileWeight rowsWith4999Cap 62497≤profileWeight rowsWith4999Cap 31249 :=
    by decide +kernel
  have link1249939 : abundance 1249939*profileWeight rowsWith4999Cap 1249939≤profileWeight rowsWith4999Cap 62497 :=
    by decide +kernel
  have link29179 : abundance 29179*profileWeight rowsWith4999Cap 29179≤profileWeight rowsWith4999Cap 1459 :=
    by decide +kernel
  have link255847 : abundance 255847*profileWeight rowsWith4999Cap 255847≤profileWeight rowsWith4999Cap 31981 :=
    by decide +kernel
  have link9999511 : abundance 9999511*profileWeight rowsWith4999Cap 9999511≤profileWeight rowsWith4999Cap 1249939 :=
    by decide +kernel
  have link2497849 : abundance 2497849*profileWeight rowsWith4999Cap 2497849≤profileWeight rowsWith4999Cap 49957 :=
    by decide +kernel
  have link524221 : abundance 524221*profileWeight rowsWith4999Cap 524221≤profileWeight rowsWith4999Cap 262111 :=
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
  exact five_odd_four_deep_chain_at29179_excludes_with_refined_charges_and_root_bound
    (by decide : 2≤57600000) restricted slotCap cap2557 cap2539 cap126949 cap163819 cap19477 cap389539
    cap49957 cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap262111 cap524221
    cap2620927 cap5408917 (fun _ => link127849) link126949 link2557 link2539 link9739 link19477
    link24979 link15991 link31981 link49957 link389539 link623263 link62497 link1249939 link29179
    link9999511 link2497849 link524221 (by decide : 2≤26) (by decide : 1≤13) le_rfl aLower
    (root_bound_with_4999_cap absent.2) prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    (by norm_num) (by decide) (by decide) absent.1 supplierCharges charge31981
    (fun _ _ _ _ mem outside _ => (outside mem).elim)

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
private theorem root_bound_of_reweighting {P : Finset ℕ} {rows : List ParentWeight} {ratio : ℚ}
    (three : profileWeight rows 3 = profileWeight commonRows 3)
    (bound : directedRootRectangleSizedAt 26 13 57600000 keepWithout131071 rows ≤
      rootCaps.prod / factor131071 * ratio)
    (nonnegative : 0 ≤ ratio) (margin : (20000221/10000000 : ℚ) / factor131071 * ratio < 2) :
    OddFourHigh1459RootBound P rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) := by
  refine ⟨keepWithout131071, fun _ _ h => h, ?_⟩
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
  have aLower := five_odd_four_core_binary_exponent_at_least_37
    (by omega : 0<a) prime balance core
  have slotCap : ∀ s∈oddFourHigh1459Slots,
      abundance s.2*profileWeight rowsWith51199Cap s.2≤profileWeight rowsWith51199Cap s.1 := by decide +kernel
  have cap2557 : (526742/526740:ℚ)≤profileWeight rowsWith51199Cap 2557 := by decide +kernel
  have cap2539 : (20312000/20311839:ℚ)≤profileWeight rowsWith51199Cap 2539 := by decide +kernel
  have cap126949 : (40623680/40623678:ℚ)≤profileWeight rowsWith51199Cap 126949 := by decide +kernel
  have cap163819 : (65199962/65199960:ℚ)≤profileWeight rowsWith51199Cap 163819 := by decide +kernel
  have cap19477 : (12192602/12192600:ℚ)≤profileWeight rowsWith51199Cap 19477 := by decide +kernel
  have cap389539 : (49860992/49860990:ℚ)≤profileWeight rowsWith51199Cap 389539 := by decide +kernel
  have cap49957 : (25577984/25577982:ℚ)≤profileWeight rowsWith51199Cap 49957 := by decide +kernel
  have cap255847 : (92616614/92616612:ℚ)≤profileWeight rowsWith51199Cap 255847 := by decide +kernel
  have cap623263 : (4986104/4986102:ℚ)≤profileWeight rowsWith51199Cap 623263 := by decide +kernel
  have cap62497 : (4999760/4999758:ℚ)≤profileWeight rowsWith51199Cap 62497 := by decide +kernel
  have cap1249939 : (182491094/182491092:ℚ)≤profileWeight rowsWith51199Cap 1249939 := by decide +kernel
  have cap9999511 : (319984352/319984350:ℚ)≤profileWeight rowsWith51199Cap 9999511 := by decide +kernel
  have cap2497849 : (304737578/304737576:ℚ)≤profileWeight rowsWith51199Cap 2497849 := by decide +kernel
  have cap31981 : (1023392/1023390:ℚ)≤profileWeight rowsWith51199Cap 31981 := by decide +kernel
  have cap262111 : (13105550/13105548:ℚ)≤profileWeight rowsWith51199Cap 262111 := by decide +kernel
  have cap524221 : (16775072/16775070:ℚ)≤profileWeight rowsWith51199Cap 524221 := by decide +kernel
  have cap2620927 : (20967416/20967414:ℚ)≤profileWeight rowsWith51199Cap 2620927 := by decide +kernel
  have cap5408917 : (108178340/108178338:ℚ)≤profileWeight rowsWith51199Cap 5408917 := by decide +kernel
  have link127849 : abundance 127849*profileWeight rowsWith51199Cap 127849≤profileWeight rowsWith51199Cap 2557 :=
    by decide +kernel
  have link126949 : abundance 126949*profileWeight rowsWith51199Cap 126949≤profileWeight rowsWith51199Cap 2539 :=
    by decide +kernel
  have link2557 : abundance 2557*profileWeight rowsWith51199Cap 2557≤profileWeight rowsWith51199Cap 1279 :=
    by decide +kernel
  have link2539 : abundance 2539*profileWeight rowsWith51199Cap 2539≤profileWeight rowsWith51199Cap 127 :=
    by decide +kernel
  have link9739 : abundance 9739*profileWeight rowsWith51199Cap 9739≤profileWeight rowsWith51199Cap 487 :=
    by decide +kernel
  have link19477 : abundance 19477*profileWeight rowsWith51199Cap 19477≤profileWeight rowsWith51199Cap 9739 :=
    by decide +kernel
  have link24979 : abundance 24979*profileWeight rowsWith51199Cap 24979≤profileWeight rowsWith51199Cap 1249 :=
    by decide +kernel
  have link15991 : abundance 15991*profileWeight rowsWith51199Cap 15991≤profileWeight rowsWith51199Cap 1999 :=
    by decide +kernel
  have link31981 : abundance 31981*profileWeight rowsWith51199Cap 31981≤profileWeight rowsWith51199Cap 15991 :=
    by decide +kernel
  have link49957 : abundance 49957*profileWeight rowsWith51199Cap 49957≤profileWeight rowsWith51199Cap 24979 :=
    by decide +kernel
  have link389539 : abundance 389539*profileWeight rowsWith51199Cap 389539≤profileWeight rowsWith51199Cap 19477 :=
    by decide +kernel
  have link623263 : abundance 623263*profileWeight rowsWith51199Cap 623263≤profileWeight rowsWith51199Cap 19477 :=
    by decide +kernel
  have link62497 : abundance 62497*profileWeight rowsWith51199Cap 62497≤profileWeight rowsWith51199Cap 31249 :=
    by decide +kernel
  have link1249939 : abundance 1249939*profileWeight rowsWith51199Cap 1249939≤profileWeight rowsWith51199Cap 62497 :=
    by decide +kernel
  have link29179 : abundance 29179*profileWeight rowsWith51199Cap 29179≤profileWeight rowsWith51199Cap 1459 :=
    by decide +kernel
  have link255847 : abundance 255847*profileWeight rowsWith51199Cap 255847≤profileWeight rowsWith51199Cap 31981 :=
    by decide +kernel
  have link9999511 : abundance 9999511*profileWeight rowsWith51199Cap 9999511≤profileWeight rowsWith51199Cap 1249939 :=
    by decide +kernel
  have link2497849 : abundance 2497849*profileWeight rowsWith51199Cap 2497849≤profileWeight rowsWith51199Cap 49957 :=
    by decide +kernel
  have link524221 : abundance 524221*profileWeight rowsWith51199Cap 524221≤profileWeight rowsWith51199Cap 262111 :=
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
  exact five_odd_four_deep_chain_at29179_excludes_with_refined_charges_and_root_bound
    (by decide : 2≤57600000) restricted slotCap cap2557 cap2539 cap126949 cap163819 cap19477 cap389539
    cap49957 cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap262111 cap524221
    cap2620927 cap5408917 (fun _ => link127849) link126949 link2557 link2539 link9739 link19477
    link24979 link15991 link31981 link49957 link389539 link623263 link62497 link1249939 link29179
    link9999511 link2497849 link524221 (by decide : 2≤26) (by decide : 1≤13) le_rfl aLower
    root_bound_with_51199_cap prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    (by norm_num) (by decide) (by decide) absent.1 supplierCharges charge31981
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

end Erdos1052.ForcedCore
