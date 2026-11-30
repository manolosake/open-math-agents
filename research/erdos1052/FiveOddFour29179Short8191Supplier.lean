import research.erdos1052.FiveOddFourDeepChainAt29179RootCharge

/-! Without 131071, the 29179 case must use one of the two shortest suppliers of 8191. -/

namespace Erdos1052.ForcedCore

open MandatoryRootsAt29179 (oddFourDeepChainMandatoryRootsAt29179Rows rowsChecked)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private abbrev late8191Rows := lowerSpecialCap rowsWith4999Cap 8191 (524224/524223 : ℚ)

set_option maxRecDepth 16000 in
private theorem late8191_checked :
    directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge 11) late8191Rows = true :=
  directed_profile_lower_special_cap rowsWith4999Cap_checked (by decide +kernel)
    (by norm_num) (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem late8191_weight_le (p : ℕ) :
    profileWeight late8191Rows p ≤ profileWeight rowsWith4999Cap p :=
  profileWeight_lowerSpecialCap_le (by decide +kernel) p

set_option maxRecDepth 16000 in
private theorem late8191_root_bound {P : Finset ℕ} :
    OddFourHigh1459RootBound P late8191Rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) := by
  let selected : Finset (ℕ × ℕ) := {(13,0)}
  have before : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = abundance 8191*(1630009/1629999 : ℚ) := by
    simp only [selected, Finset.prod_singleton]
    exact (root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have after : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter ∅)
      late8191Rows v.1 v.2) = abundance 8191*(524224/524223 : ℚ) := by
    simp only [selected, Finset.prod_singleton]
    exact (root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  exact reweighted_root_bound_with_filter (by simp) (fun _ h => h) late8191_checked late8191_weight_le
    (by decide +kernel) (by decide : selected ⊆ rectangle29179) before after
    (by norm_num [abundance]) (by norm_num [abundance]) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_8191_uses_one_of_two_short_suppliers {a e : ℕ} {P : Finset ℕ}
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
    (163819∈P ∧ 262111∉P) ∨ (262111∈P ∧ 163819∉P) := by
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  by_cases has163819 : 163819∈P
  · refine Or.inl ⟨has163819, ?_⟩
    intro has262111
    have eq := unique 8191 (by norm_num) (by decide) (by decide)
      163819 has163819 262111 has262111 (by decide) (by decide)
    omega
  refine Or.inr ⟨?_, has163819⟩
  by_contra no262111
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have restricted : directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge 131071)
      late8191Rows = true :=
    directed_profile_of_restricting_edges late8191_checked (fun _ _ h => high1459_edge_to_11 h)
  have oldCharges := five_odd_four_refined_supplier_charges rowsChecked
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at rowsChecked (by decide) lo (by decide +kernel))
  have transfer {p q : ℕ} (same : profileWeight late8191Rows q =
        profileWeight oddFourDeepChainMandatoryRootsAt29179Rows q)
      (old : abundance p * profileWeight oddFourDeepChainMandatoryRootsAt29179Rows p ≤
        profileWeight oddFourDeepChainMandatoryRootsAt29179Rows q) :
      abundance p * profileWeight late8191Rows p ≤ profileWeight late8191Rows q := by
    rw [same]
    have lower := (late8191_weight_le p).trans (profileWeight_lowerSpecialCap_le (by decide +kernel) p)
    exact (mul_le_mul_of_nonneg_left lower (by unfold abundance; positivity)).trans old
  have supplierCharges : OddFourDeepChainSupplierCharges P late8191Rows := by
    refine ⟨?_, ?_, fun p hp div lo => transfer (by decide +kernel) (oldCharges.at5119 p hp div lo),
      fun p hp div => transfer (by decide +kernel) (oldCharges.at127849 p hp div),
      fun p hp div => transfer (by decide +kernel) (oldCharges.at29179 p hp div)⟩
    · intro p hp div lo
      rcases five_odd_four_8191_refined_high_supplier_cases prime balance no2mod3 core hp div lo with rfl | lower
      · exact (has163819 hp).elim
      rcases five_odd_four_8191_after_163819_cases prime balance no2mod3 core hp div lower with rfl | later
      · exact (no262111 hp).elim
      · exact directed_profile_charge_at restricted (by decide) later (by decide +kernel)
    · intro p hp div _
      have options := five_odd_four_29179_4999_medium_supplier_cases prime balance no2mod3 no313 required hp div
      have lower : 63987199≤p := by omega
      exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight late8191Rows p≤profileWeight late8191Rows 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl | larger
    · decide +kernel
    · exact directed_profile_charge_at restricted (by decide) larger (by decide +kernel)
  exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    late8191_root_bound prime balance odd a3 no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent supplierCharges
    (five_odd_four_deep_chain_default_2539_charge restricted (by decide +kernel) (by decide +kernel)
      prime balance no2mod3 core) charge31981 (fun _ _ _ _ mem outside _ => (outside mem).elim)

end Erdos1052.ForcedCore
