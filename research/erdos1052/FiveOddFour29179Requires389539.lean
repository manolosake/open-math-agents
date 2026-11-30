import research.erdos1052.FiveOddFour29179LargeRootExclusion
import research.erdos1052.FiveOddFour29179Short8191Supplier

/-! The late 262111 supplier branch requires the shortest available supplier of 19477. -/

namespace Erdos1052.ForcedCore

open MandatoryRootsAt29179 (oddFourDeepChainMandatoryRootsAt29179Rows rowsChecked)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private abbrev no389539Special := insert 14939647 oddFourDeepChainAt29179Special
private abbrev supplier14939647 : ParentWeight := ⟨14939647, 0, terminalFactor 746982349⟩
private abbrev with14939647 := supplier14939647 :: rowsWith4999Cap

private def no389539Caps : List (ℕ × ℚ) :=
  [(19, 194560000/186745587), (31, 81920/80421), (37, 189440000/186745587),
   (61, 2498560/2493051), (73, 186880000/186745587), (487, 2493440/2493051),
   (1459, 186752000/186745587), (8191, 3276400/3276387), (9739, 2493184/2493051),
   (19477, 2493056/2493051), (29179, 186745600/186745587), (262111, 6552775/6552774)]

private abbrev no389539Rows := with14939647.map (updateParentCap no389539Caps)

private theorem no389539_contains_base : oddFourDeepChainAt29179Special ⊆ no389539Special :=
  fun _ h => Finset.mem_insert_of_mem h

set_option maxRecDepth 16000 in
private theorem no389539_caps_checked : ∀ row∈with14939647,
    1 ≤ (updateParentCap no389539Caps row).cap ∧
      (updateParentCap no389539Caps row).cap ≤ row.cap ∧
      (row.prime∉no389539Special → (updateParentCap no389539Caps row).cap=row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem no389539_rows_checked :
    directedProfileOK no389539Special (oddFourHigh1459Edge 11) no389539Rows = true := by
  have wider := directed_profile_of_more_special rowsWith4999Cap_checked no389539_contains_base
  have extended : directedProfileOK no389539Special (oddFourHigh1459Edge 11) with14939647 = true :=
    directed_profile_cons_special wider (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact directed_profile_update_caps extended no389539_caps_checked

set_option maxRecDepth 16000 in
private theorem no389539_weights_le (p : ℕ) :
    profileWeight no389539Rows p ≤ profileWeight rowsWith4999Cap p := calc
  _ ≤ profileWeight with14939647 p :=
    profileWeight_update_caps_le (fun row h => (no389539_caps_checked row h).2.1) p
  _ ≤ _ := profileWeight_cons_le (by decide +kernel) p

set_option maxRecDepth 16000 in
private theorem no389539_root_bound {P : Finset ℕ} :
    OddFourHigh1459RootBound P no389539Rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) := by
  let selected : Finset (ℕ × ℕ) := {(2,1), (5,0), (13,0)}
  have distinct19 : (2,1)∉({(5,0), (13,0)} : Finset (ℕ × ℕ)) := by decide
  have distinct31 : (5,0)∉({(13,0)} : Finset (ℕ × ℕ)) := by decide
  have before19 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 2 1 =
      abundance 19*(7782400/7469823 : ℚ) :=
    (root_entry_weight (p:=19) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have before31 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 5 0 =
      abundance 31*(5079040/4986099 : ℚ) :=
    (root_entry_weight (p:=31) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have before8191 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 13 0 =
      abundance 8191*(1630009/1629999 : ℚ) :=
    (root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have after19 : directedRootFilteredFactorAt 57600000 (highRootFilter ∅) no389539Rows 2 1 =
      abundance 19*(194560000/186745587 : ℚ) :=
    (root_entry_weight (p:=19) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have after31 : directedRootFilteredFactorAt 57600000 (highRootFilter ∅) no389539Rows 5 0 =
      abundance 31*(81920/80421 : ℚ) :=
    (root_entry_weight (p:=31) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have after8191 : directedRootFilteredFactorAt 57600000 (highRootFilter ∅) no389539Rows 13 0 =
      abundance 8191*(3276400/3276387 : ℚ) :=
    (root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  refine reweighted_root_bound_with_filter (excluded:=(∅ : Finset ℕ)) (selected:=selected)
    (oldProduct:=abundance 19*(7782400/7469823 : ℚ)*
      (abundance 31*(5079040/4986099 : ℚ)*(abundance 8191*(1630009/1629999 : ℚ))))
    (newProduct:=abundance 19*(194560000/186745587 : ℚ)*
      (abundance 31*(81920/80421 : ℚ)*(abundance 8191*(3276400/3276387 : ℚ))))
    (by simp) no389539_contains_base no389539_rows_checked no389539_weights_le
    (by decide +kernel) (by decide : selected ⊆ rectangle29179) ?_ ?_
    (by norm_num [abundance]) (by norm_num [abundance]) (by decide +kernel)
  · change (∏ v∈({(2,1), (5,0), (13,0)} : Finset (ℕ × ℕ)),
      directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap v.1 v.2) = _
    rw [Finset.prod_insert distinct19, Finset.prod_insert distinct31, Finset.prod_singleton,
      before19, before31, before8191]
  · change (∏ v∈({(2,1), (5,0), (13,0)} : Finset (ℕ × ℕ)),
      directedRootFilteredFactorAt 57600000 (highRootFilter ∅) no389539Rows v.1 v.2) = _
    rw [Finset.prod_insert distinct19, Finset.prod_insert distinct31, Finset.prod_singleton,
      after19, after31, after8191]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_has_389539_if_131071_163819_524221_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (no163819 : 163819∉P) (no524221 : 524221∉P) : 389539∈P := by
  by_contra no389539
  have short := five_odd_four_29179_8191_uses_one_of_two_short_suppliers
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have p262111 := (short.resolve_left (fun h => no163819 h.1)).1
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have restricted : directedProfileOK no389539Special (oddFourHigh1459Edge 131071) no389539Rows = true :=
    directed_profile_of_restricting_edges no389539_rows_checked (fun _ _ h => high1459_edge_to_11 h)
  have oldCharges := five_odd_four_refined_supplier_charges rowsChecked
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at rowsChecked (by decide) lo (by decide +kernel))
  have transfer {p q : ℕ} (same : profileWeight no389539Rows q =
        profileWeight oddFourDeepChainMandatoryRootsAt29179Rows q)
      (old : abundance p*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows p≤
        profileWeight oddFourDeepChainMandatoryRootsAt29179Rows q) :
      abundance p*profileWeight no389539Rows p≤profileWeight no389539Rows q := by
    rw [same]
    have lower := (no389539_weights_le p).trans (profileWeight_lowerSpecialCap_le (by decide +kernel) p)
    exact (mul_le_mul_of_nonneg_left lower (by unfold abundance; positivity)).trans old
  have supplierCharges : OddFourDeepChainSupplierCharges P no389539Rows := by
    refine ⟨?_, ?_, fun p hp div lo => transfer (by decide +kernel) (oldCharges.at5119 p hp div lo),
      fun p hp div => transfer (by decide +kernel) (oldCharges.at127849 p hp div), ?_⟩
    · intro p hp div _
      rw [unique 8191 (by norm_num) (by decide) (by decide) p hp 262111 p262111 div (by decide)]
      decide +kernel
    · intro p hp div _
      have cases := five_odd_four_29179_4999_medium_supplier_cases prime balance no2mod3 no313 required hp div
      have lower : 63987199≤p := by omega
      exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
    · intro p hp div
      rcases five_odd_four_29179_medium_supplier_cases prime balance no2mod3 no313 required hp div with rfl | later
      · decide +kernel
      · have lower : 148170961≤p := by omega
        exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight no389539Rows p≤profileWeight no389539Rows 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl | larger
    · decide +kernel
    · exact directed_profile_charge_at restricted (by decide) larger (by decide +kernel)
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (mem : q∈no389539Special)
      (outside : q∉oddFourDeepChainAt29179Special) (div : q∣p+1) :
      abundance p*profileWeight no389539Rows p≤profileWeight no389539Rows q := by
    have equal : q=14939647 := (Finset.mem_insert.mp mem).resolve_right outside
    subst q
    obtain ⟨r, hr, dr, floor⟩ := five_odd_four_14939647_needs_large_supplier prime balance
      fourDvd no2mod3 core hq
    rw [←unique 14939647 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr] at floor
    exact directed_profile_charge_at restricted (by decide) floor (by decide +kernel)
  exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun h => (no524221 h).elim) (fun h => (no389539 h).elim)
    no389539_root_bound prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent supplierCharges
    (five_odd_four_deep_chain_default_2539_charge restricted (by decide +kernel)
      (by decide +kernel) prime balance no2mod3 core) charge31981 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_389539_refined_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (a3 : ¬3∣a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (p9739 : 9739∈P) (mem : 389539∈P) :
    ∃ r∈P, 389539∣r+1 ∧ (r=49860991 ∨ 77907799≤r) := by
  obtain ⟨r, hr, divides, lower⟩ := five_odd_four_389539_needs_large_supplier
    prime balance a3 four no2mod3 core p9739 mem
  have table : ∀ k : Fin 200, k.val%6=2 → 128≤k.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣k.val) →
      k.val=128 ∨ ∃ d∈({31} : Finset ℕ), 1<d ∧ d<389539*k.val-1 ∧ d∣389539*k.val-1 := by
    decide +kernel
  exact ⟨r, hr, divides, five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) divides lower table⟩

end Erdos1052.ForcedCore
