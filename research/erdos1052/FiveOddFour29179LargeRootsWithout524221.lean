import research.erdos1052.FiveOddFour29179Short8191Supplier

/-! A late supplier of 262111 forces both large roots in the 29179 case. -/

namespace Erdos1052.ForcedCore

open MandatoryRootsAt29179 (oddFourDeepChainMandatoryRootsAt29179Rows rowsChecked)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private abbrev rowsWith262111Tail := lowerSpecialCap rowsWith4999Cap 262111 (13105550/13105548 : ℚ)
private abbrev no524221Rows := lowerSpecialCap rowsWith262111Tail 8191 (3276400/3276387 : ℚ)

set_option maxRecDepth 16000 in
private theorem no524221_rows_checked :
    directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge 11) no524221Rows = true := by
  have tailChecked : directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge 11)
      rowsWith262111Tail = true :=
    directed_profile_lower_special_cap rowsWith4999Cap_checked (by decide +kernel)
      (by norm_num) (by decide +kernel)
  exact directed_profile_lower_special_cap tailChecked (by decide +kernel) (by norm_num) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem no524221_weights_le (p : ℕ) :
    profileWeight no524221Rows p ≤ profileWeight rowsWith4999Cap p := calc
  _ ≤ profileWeight rowsWith262111Tail p := profileWeight_lowerSpecialCap_le (by decide +kernel) p
  _ ≤ _ := profileWeight_lowerSpecialCap_le (by decide +kernel) p

set_option maxRecDepth 16000 in
private theorem no524221_root_bound {P : Finset ℕ} {r : ℕ}
    (chosen : r∈({799999, 1249999} : Finset ℕ)) (absent : r∉P) :
    OddFourHigh1459RootBound P no524221Rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) := by
  have missing : ∀ p∈({r} : Finset ℕ), p∉P := by simpa using absent
  have before8191 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 13 0 =
      abundance 8191*(1630009/1629999 : ℚ) :=
    (root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have after8191 (different : 8191≠r) :
      directedRootFilteredFactorAt 57600000 (highRootFilter {r}) no524221Rows 13 0 =
        abundance 8191*(3276400/3276387 : ℚ) := by
    have kept : highRootFilter {r} 8191 = true := by
      have original : keepWithout131071 8191 = true := by decide +kernel
      simp only [highRootFilter, original, Bool.true_and, Finset.mem_singleton, decide_eq_true_eq]
      exact different
    exact (root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num) kept).trans
      (by decide +kernel)
  have removedRoot {i j : ℕ} (value : 2^i*5^j-1=r) :
      directedRootFilteredFactorAt 57600000 (highRootFilter {r}) no524221Rows i j = 1 := by
    simp [directedRootFilteredFactorAt, highRootFilter, value]
  simp only [Finset.mem_insert, Finset.mem_singleton] at chosen
  rcases chosen with rfl | rfl
  · have beforeRoot : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 8 5 =
        abundance 799999*(29599963/29599962 : ℚ) :=
      (root_entry_weight (p:=799999) (by decide) (by decide) (by decide) (by norm_num)
        (by decide +kernel)).trans (by decide +kernel)
    have distinct : (8,5)∉({(13,0)} : Finset (ℕ × ℕ)) := by decide
    refine reweighted_root_bound_with_filter (selected:={(8,5), (13,0)})
      (oldProduct:=abundance 799999*(29599963/29599962 : ℚ)*(abundance 8191*(1630009/1629999 : ℚ)))
      (newProduct:=abundance 8191*(3276400/3276387 : ℚ))
      missing (fun _ h => h) no524221_rows_checked no524221_weights_le (by decide +kernel) (by decide)
      ?_ ?_ (by norm_num [abundance]) (by norm_num [abundance]) (by decide +kernel)
    · rw [Finset.prod_insert distinct, Finset.prod_singleton, beforeRoot, before8191]
    · rw [Finset.prod_insert distinct, Finset.prod_singleton, removedRoot (by decide), one_mul,
        after8191 (by decide)]
  · have beforeRoot : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 4 7 =
        abundance 1249999*(29999976/29999963 : ℚ) :=
      (root_entry_weight (p:=1249999) (by decide) (by decide) (by decide) (by norm_num)
        (by decide +kernel)).trans (by decide +kernel)
    have distinct : (4,7)∉({(13,0)} : Finset (ℕ × ℕ)) := by decide
    refine reweighted_root_bound_with_filter (selected:={(4,7), (13,0)})
      (oldProduct:=abundance 1249999*(29999976/29999963 : ℚ)*(abundance 8191*(1630009/1629999 : ℚ)))
      (newProduct:=abundance 8191*(3276400/3276387 : ℚ))
      missing (fun _ h => h) no524221_rows_checked no524221_weights_le (by decide +kernel) (by decide)
      ?_ ?_ (by norm_num [abundance]) (by norm_num [abundance]) (by decide +kernel)
    · rw [Finset.prod_insert distinct, Finset.prod_singleton, beforeRoot, before8191]
    · rw [Finset.prod_insert distinct, Finset.prod_singleton, removedRoot (by decide), one_mul,
        after8191 (by decide)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_both_large_roots_if_131071_163819_524221_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (no163819 : 163819∉P) (no524221 : 524221∉P) :
    799999∈P ∧ 1249999∈P := by
  have short := five_odd_four_29179_8191_uses_one_of_two_short_suppliers
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have p262111 := (short.resolve_left (fun h => no163819 h.1)).1
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have restricted : directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge 131071)
      no524221Rows = true :=
    directed_profile_of_restricting_edges no524221_rows_checked (fun _ _ h => high1459_edge_to_11 h)
  have oldCharges := five_odd_four_refined_supplier_charges rowsChecked
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at rowsChecked (by decide) lo (by decide +kernel))
  have transfer {p q : ℕ} (same : profileWeight no524221Rows q =
        profileWeight oddFourDeepChainMandatoryRootsAt29179Rows q)
      (old : abundance p * profileWeight oddFourDeepChainMandatoryRootsAt29179Rows p ≤
        profileWeight oddFourDeepChainMandatoryRootsAt29179Rows q) :
      abundance p * profileWeight no524221Rows p ≤ profileWeight no524221Rows q := by
    rw [same]
    have lower := (no524221_weights_le p).trans (profileWeight_lowerSpecialCap_le (by decide +kernel) p)
    exact (mul_le_mul_of_nonneg_left lower (by unfold abundance; positivity)).trans old
  have supplierCharges : OddFourDeepChainSupplierCharges P no524221Rows := by
    refine ⟨?_, ?_, fun p hp div lo => transfer (by decide +kernel) (oldCharges.at5119 p hp div lo),
      fun p hp div => transfer (by decide +kernel) (oldCharges.at127849 p hp div),
      fun p hp div => transfer (by decide +kernel) (oldCharges.at29179 p hp div)⟩
    · intro p hp div _
      rw [unique 8191 (by norm_num) (by decide) (by decide) p hp 262111 p262111 div (by decide)]
      decide +kernel
    · intro p hp div _
      have options := five_odd_four_29179_4999_medium_supplier_cases prime balance no2mod3 no313 required hp div
      have lower : 63987199≤p := by omega
      exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight no524221Rows p≤profileWeight no524221Rows 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl | larger
    · decide +kernel
    · exact directed_profile_charge_at restricted (by decide) larger (by decide +kernel)
  have both : ∀ r∈({799999, 1249999} : Finset ℕ), r∈P := by
    intro r choice
    by_contra missing
    exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun h => (no524221 h).elim)
      (fun _ => by decide +kernel)
      (no524221_root_bound choice missing) prime balance odd a3 no2mod3 minimum emin four core no313
      p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent
      supplierCharges (five_odd_four_deep_chain_default_2539_charge restricted (by decide +kernel)
        (by decide +kernel) prime balance no2mod3 core)
      charge31981 (fun _ _ _ _ mem outside _ => (outside mem).elim)
  exact ⟨both _ (by decide), both _ (by decide)⟩

end Erdos1052.ForcedCore
