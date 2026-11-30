import research.erdos1052.FiveOddFour29179LargeCofactors

/-! An upper bound for the low-support branch without 799999 or 1249999. -/

namespace Erdos1052.ForcedCore

open MandatoryRootsAt29179
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def updateParentCap (updates : List (ℕ × ℚ)) (row : ParentWeight) : ParentWeight :=
  match updates.find? (fun u => u.1 == row.prime) with
  | none => row
  | some u => {row with cap := u.2}

@[simp] private theorem updateParentCap_prime (updates : List (ℕ × ℚ)) (row : ParentWeight) :
    (updateParentCap updates row).prime = row.prime := by
  unfold updateParentCap
  split <;> rfl

@[simp] private theorem updateParentCap_width (updates : List (ℕ × ℚ)) (row : ParentWeight) :
    (updateParentCap updates row).width = row.width := by
  unfold updateParentCap
  split <;> rfl

theorem profileWeight_update_caps_le {updates : List (ℕ × ℚ)} {rows : List ParentWeight}
    (lower : ∀ row∈rows, (updateParentCap updates row).cap ≤ row.cap) (p : ℕ) :
    profileWeight (rows.map (updateParentCap updates)) p ≤ profileWeight rows p := by
  unfold profileWeight
  rw [List.find?_map]
  simp only [Function.comp_apply, updateParentCap_prime]
  cases found : rows.find? (fun row => row.prime == p) with
  | none => exact le_rfl
  | some row => exact lower row (List.mem_of_find?_eq_some found)

theorem directed_profile_update_caps
    {updates : List (ℕ × ℚ)} {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true)
    (caps : ∀ row∈rows, 1 ≤ (updateParentCap updates row).cap ∧
      (updateParentCap updates row).cap ≤ row.cap ∧
      (row.prime ∉ special → (updateParentCap updates row).cap = row.cap)) :
    directedProfileOK special edge (rows.map (updateParentCap updates)) = true := by
  apply List.all_eq_true.mpr
  intro row mem
  rcases List.mem_map.mp mem with ⟨old, original, rfl⟩
  have limits := caps old original
  have previous := of_decide_eq_true (List.all_eq_true.mp checked old original)
  apply decide_eq_true
  simp only [updateParentCap_prime, updateParentCap_width]
  refine ⟨limits.1, limits.2.1.trans previous.2.1, fun ordinary => ?_⟩
  rw [limits.2.2 ordinary]
  exact (windowValue_le_of_weights_le
    (profileWeight_update_caps_le (fun entry h => (caps entry h).2.1))
    (edge old.prime) old.width old.prime).trans (previous.2.2 ordinary)

private abbrev additionalSpecial : Finset ℕ :=
  {997,199399,199999,1310719} ∪ oddFour29179LargeRootSupplierCofactorFloors.image Prod.fst

private abbrev tightSpecial := oddFourDeepChainAt29179Special ∪ additionalSpecial

private abbrev added63987199 : ParentWeight := ⟨63987199, 0, terminalFactor 3199359949⟩
private abbrev added14939647 : ParentWeight := ⟨14939647, 0, terminalFactor 746982349⟩
private abbrev rowsWithAdded := added14939647 :: added63987199 :: rowsWith4999Cap

private def tightUpdates : List (ℕ × ℚ) :=
  [(19, 194560000/186745587), (37, 189440000/186745587), (73, 186880000/186745587), (499,
   199600000/199398999), (997, 199400000/199398999), (1459, 186752000/186745587), (4999,
   799840000/799839987), (29179, 186745600/186745587), (199399, 199399000/199398999), (199999,
   51199744/51199743), (1310719, 2621438000/2621437749), (3124999, 312499900/312499899), (3276799,
   32767990/32767989), (4999999, 799999840/799999839), (7812499, 31999995904/31999995903),
   (10485751, 2621437750/2621437749), (12499999, 7812499375/7812499374), (19999999,
   319999984/319999983), (20479999, 204799990/204799989)]

private abbrev tightRows := rowsWithAdded.map (updateParentCap tightUpdates)

private theorem tightSpecial_contains_base : oddFourDeepChainAt29179Special ⊆ tightSpecial :=
  fun _ h => Finset.mem_union_left _ h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem tightUpdates_checked : ∀ row∈rowsWithAdded,
    1 ≤ (updateParentCap tightUpdates row).cap ∧
    (updateParentCap tightUpdates row).cap ≤ row.cap ∧
    (row.prime ∉ tightSpecial → (updateParentCap tightUpdates row).cap = row.cap) :=
  by decide +kernel

set_option maxRecDepth 16000 in
private theorem rowsWithAdded_checked :
    directedProfileOK tightSpecial (oddFourHigh1459Edge 11) rowsWithAdded = true := by
  have widened := directed_profile_of_more_special rowsWith4999Cap_checked tightSpecial_contains_base
  have first := directed_profile_cons_special (entry:=added63987199) widened
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact directed_profile_cons_special first (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tightRows_checked :
    directedProfileOK tightSpecial (oddFourHigh1459Edge 11) tightRows = true :=
  directed_profile_update_caps rowsWithAdded_checked tightUpdates_checked

set_option maxRecDepth 16000 in
private theorem tight_weight_le (p : ℕ) :
    profileWeight tightRows p ≤ profileWeight rowsWith4999Cap p := calc
  _ ≤ profileWeight rowsWithAdded p :=
    profileWeight_update_caps_le (fun row h => (tightUpdates_checked row h).2.1) p
  _ ≤ profileWeight (added63987199 :: rowsWith4999Cap) p := profileWeight_cons_le (by decide +kernel) p
  _ ≤ _ := profileWeight_cons_le (by decide +kernel) p

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem tight_root_bound {P : Finset ℕ} (no799999 : 799999 ∉ P) (no1249999 : 1249999 ∉ P) :
    OddFourHigh1459RootBound P tightRows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) := by
  let removed : Finset ℕ := {799999, 1249999}
  let selected : Finset (ℕ × ℕ) := {(2,1), (2,3), (3,4), (6,5), (8,5), (4,7), (18,1), (3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)}
  have absent : ∀ p∈removed, p∉P := by
    intro p hp
    simp only [removed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact no799999
    · exact no1249999
  have before19 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      2 1 = (8192000/7469823 : ℚ) := by
    refine (root_entry_weight (p:=19) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after19 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      2 1 = (204800000/186745587 : ℚ) := by
    refine (root_entry_weight (p:=19) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before499 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      2 3 = (14500000/14456427 : ℚ) := by
    refine (root_entry_weight (p:=499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after499 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      2 3 = (200000000/199398999 : ℚ) := by
    refine (root_entry_weight (p:=499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before4999 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      3 4 = (32000000/31993599 : ℚ) := by
    refine (root_entry_weight (p:=4999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after4999 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      3 4 = (800000000/799839987 : ℚ) := by
    refine (root_entry_weight (p:=4999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before199999 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      6 5 = (14500000/14499927 : ℚ) := by
    refine (root_entry_weight (p:=199999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after199999 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      6 5 = (51200000/51199743 : ℚ) := by
    refine (root_entry_weight (p:=199999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before799999 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      8 5 = (14800000/14799981 : ℚ) := by
    refine (root_entry_weight (p:=799999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after799999 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      8 5 = 1 := by
    decide +kernel
  have before1249999 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      4 7 = (30000000/29999963 : ℚ) := by
    refine (root_entry_weight (p:=1249999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after1249999 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      4 7 = 1 := by
    decide +kernel
  have before1310719 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      18 1 = (7864320/7864313 : ℚ) := by
    refine (root_entry_weight (p:=1310719) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after1310719 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      18 1 = (2621440000/2621437749 : ℚ) := by
    refine (root_entry_weight (p:=1310719) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before3124999 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      3 8 = (31250000/31249989 : ℚ) := by
    refine (root_entry_weight (p:=3124999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after3124999 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      3 8 = (312500000/312499899 : ℚ) := by
    refine (root_entry_weight (p:=3124999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before3276799 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      17 2 = (2949120/2949119 : ℚ) := by
    refine (root_entry_weight (p:=3276799) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after3276799 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      17 2 = (32768000/32767989 : ℚ) := by
    refine (root_entry_weight (p:=3276799) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before4999999 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      6 7 = (30000000/29999993 : ℚ) := by
    refine (root_entry_weight (p:=4999999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after4999999 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      6 7 = (800000000/799999839 : ℚ) := by
    refine (root_entry_weight (p:=4999999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before7812499 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      2 9 = (6250000/6249999 : ℚ) := by
    refine (root_entry_weight (p:=7812499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after7812499 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      2 9 = (32000000000/31999995903 : ℚ) := by
    refine (root_entry_weight (p:=7812499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before12499999 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      5 8 = (9375000/9374999 : ℚ) := by
    refine (root_entry_weight (p:=12499999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after12499999 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      5 8 = (3906250000/3906249687 : ℚ) := by
    refine (root_entry_weight (p:=12499999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before19999999 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      8 7 = (40000000/39999997 : ℚ) := by
    refine (root_entry_weight (p:=19999999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after19999999 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      8 7 = (320000000/319999983 : ℚ) := by
    refine (root_entry_weight (p:=19999999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have before20479999 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap
      15 4 = (40960000/40959997 : ℚ) := by
    refine (root_entry_weight (p:=20479999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have after20479999 : directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows
      15 4 = (204800000/204799989 : ℚ) := by
    refine (root_entry_weight (p:=20479999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans ?_
    decide +kernel
  have outside0 : (2,1) ∉ ({(2,3), (3,4), (6,5), (8,5), (4,7), (18,1), (3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside1 : (2,3) ∉ ({(3,4), (6,5), (8,5), (4,7), (18,1), (3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside2 : (3,4) ∉ ({(6,5), (8,5), (4,7), (18,1), (3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside3 : (6,5) ∉ ({(8,5), (4,7), (18,1), (3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside4 : (8,5) ∉ ({(4,7), (18,1), (3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside5 : (4,7) ∉ ({(18,1), (3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside6 : (18,1) ∉ ({(3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside7 : (3,8) ∉ ({(17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside8 : (17,2) ∉ ({(6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside9 : (6,7) ∉ ({(2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside10 : (2,9) ∉ ({(5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside11 : (5,8) ∉ ({(8,7), (15,4)} : Finset (ℕ × ℕ)) := by decide
  have outside12 : (8,7) ∉ ({(15,4)} : Finset (ℕ × ℕ)) := by decide
  have oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = (8192000/7469823 : ℚ) * ((14500000/14456427 : ℚ) * ((32000000/31993599 : ℚ) * ((14500000/14499927 : ℚ) * ((14800000/14799981 : ℚ) * ((30000000/29999963 : ℚ) * ((7864320/7864313 : ℚ) * ((31250000/31249989 : ℚ) * ((2949120/2949119 : ℚ) * ((30000000/29999993 : ℚ) * ((6250000/6249999 : ℚ) * ((9375000/9374999 : ℚ) * ((40000000/39999997 : ℚ) * ((40960000/40959997 : ℚ)))))))))))))) := by
    change (∏ v∈({(2,1), (2,3), (3,4), (6,5), (8,5), (4,7), (18,1), (3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)),
      directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap v.1 v.2) = _
    rw [Finset.prod_insert outside0, Finset.prod_insert outside1, Finset.prod_insert outside2, Finset.prod_insert outside3,
      Finset.prod_insert outside4, Finset.prod_insert outside5, Finset.prod_insert outside6, Finset.prod_insert outside7,
      Finset.prod_insert outside8, Finset.prod_insert outside9, Finset.prod_insert outside10, Finset.prod_insert outside11,
      Finset.prod_insert outside12, Finset.prod_singleton, before19, before499,
      before4999, before199999, before799999, before1249999,
      before1310719, before3124999, before3276799, before4999999,
      before7812499, before12499999, before19999999, before20479999]
  have newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter removed)
      tightRows v.1 v.2) = (204800000/186745587 : ℚ) * ((200000000/199398999 : ℚ) * ((800000000/799839987 : ℚ) * ((51200000/51199743 : ℚ) * (1 * (1 * ((2621440000/2621437749 : ℚ) * ((312500000/312499899 : ℚ) * ((32768000/32767989 : ℚ) * ((800000000/799999839 : ℚ) * ((32000000000/31999995903 : ℚ) * ((3906250000/3906249687 : ℚ) * ((320000000/319999983 : ℚ) * ((204800000/204799989 : ℚ)))))))))))))) := by
    change (∏ v∈({(2,1), (2,3), (3,4), (6,5), (8,5), (4,7), (18,1), (3,8), (17,2), (6,7), (2,9), (5,8), (8,7), (15,4)} : Finset (ℕ × ℕ)),
      directedRootFilteredFactorAt 57600000 (highRootFilter removed) tightRows v.1 v.2) = _
    rw [Finset.prod_insert outside0, Finset.prod_insert outside1, Finset.prod_insert outside2, Finset.prod_insert outside3,
      Finset.prod_insert outside4, Finset.prod_insert outside5, Finset.prod_insert outside6, Finset.prod_insert outside7,
      Finset.prod_insert outside8, Finset.prod_insert outside9, Finset.prod_insert outside10, Finset.prod_insert outside11,
      Finset.prod_insert outside12, Finset.prod_singleton, after19, after499,
      after4999, after199999, after799999, after1249999,
      after1310719, after3124999, after3276799, after4999999,
      after7812499, after12499999, after19999999, after20479999]
  exact reweighted_root_bound_with_filter absent tightSpecial_contains_base tightRows_checked tight_weight_le
    (by decide +kernel) (by decide : selected ⊆ rectangle29179) oldSelected newSelected
    (by positivity) (by positivity) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem five_odd_four_29179_one_of_two_large_roots_if_131071_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071 ∉ P) : 799999 ∈ P ∨ 1249999 ∈ P := by
  by_contra noRoots
  push Not at noRoots
  have options := five_odd_four_29179_large_root_alternatives_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have present163819 := ((options.resolve_left noRoots.1).resolve_left noRoots.2).1
  have six := five_odd_four_29179_six_more_if_131071_absent prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent
  have p199399 := six.2.1
  have p199999 := six.2.2.1
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have classified := five_odd_four_29179_support_up_to_255847_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have restricted : directedProfileOK tightSpecial (oddFourHigh1459Edge 131071) tightRows = true :=
    directed_profile_of_restricting_edges tightRows_checked (fun _ _ h => high1459_edge_to_11 h)
  have oldCharges := five_odd_four_refined_supplier_charges rowsChecked
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    prime balance no2mod3 core no313 (required (by decide +kernel))
    (by
      intro p hp div
      have lo := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at rowsChecked (by decide) lo (by decide +kernel))
  have transfer {p q : ℕ} (same : profileWeight tightRows q =
        profileWeight oddFourDeepChainMandatoryRootsAt29179Rows q)
      (old : abundance p * profileWeight oddFourDeepChainMandatoryRootsAt29179Rows p ≤
        profileWeight oddFourDeepChainMandatoryRootsAt29179Rows q) :
      abundance p * profileWeight tightRows p ≤ profileWeight tightRows q := by
    rw [same]
    have lower : profileWeight tightRows p ≤ profileWeight oddFourDeepChainMandatoryRootsAt29179Rows p :=
      (tight_weight_le p).trans (profileWeight_lowerSpecialCap_le (by decide +kernel) p)
    exact (mul_le_mul_of_nonneg_left lower (by unfold abundance; positivity)).trans old
  have supplierCharges : OddFourDeepChainSupplierCharges P tightRows := by
    refine ⟨fun p hp div lo => transfer (by decide +kernel) (oldCharges.at8191 p hp div lo),
      ?_,
      fun p hp div lo => transfer (by decide +kernel) (oldCharges.at5119 p hp div lo),
      fun p hp div => transfer (by decide +kernel) (oldCharges.at127849 p hp div), ?_⟩
    · intro p hp div _
      rcases five_odd_four_29179_4999_supplier_cases_with_199399
          prime balance no2mod3 no313 required p199399 hp div with rfl | larger
      · decide +kernel
      · exact directed_profile_charge_at restricted (by decide) larger (by decide +kernel)
    · intro p hp div
      rcases five_odd_four_29179_medium_supplier_cases prime balance no2mod3 no313 required hp div
          with rfl | larger
      · decide +kernel
      · have lower : 148170961 ≤ p := by omega
        exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
  have cap31981 : (1023392/1023390:ℚ) ≤ profileWeight tightRows 31981 := by decide +kernel
  have link255847 : abundance 255847*profileWeight tightRows 255847≤profileWeight tightRows 31981 :=
    by decide +kernel
  have charge31981 (p : ℕ) (hp : p∈P) (div : 31981∣p+1) (lower : 255847≤p) :
      abundance p*profileWeight tightRows p≤profileWeight tightRows 31981 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link255847
    · exact directed_profile_charge_at restricted (by decide) large
        ((show terminalFactor 1023391≤1023392/1023390 by norm_num [terminalFactor]).trans cap31981)
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  obtain ⟨r199399, hr199399, rd199399, rf199399⟩ := five_odd_four_199399_has_supplier_at_least_398797999
    prime balance odd no2mod3 minimum emin four core no313 p997 p199399
  obtain ⟨r199999, hr199999, rd199999, rf199999⟩ := five_odd_four_29179_199999_needs_medium_supplier
    prime balance no2mod3 no313 fourDvd required p199999
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have eachFloor : ∀ q ∈ oddFour29179LargeRootSupplierCofactorFloors,
      2 < q.1*q.2-1 ∧ terminalFactor (q.1*q.2-1) ≤ profileWeight tightRows q.1 := by decide +kernel
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (mem : q∈tightSpecial)
      (outside : q∉oddFourDeepChainAt29179Special) (div : q∣p+1) :
      abundance p * profileWeight tightRows p ≤ profileWeight tightRows q := by
    have added : q∈additionalSpecial := (Finset.mem_union.mp mem).resolve_left outside
    rcases Finset.mem_union.mp added with explicit | computed
    · simp only [Finset.mem_insert, Finset.mem_singleton] at explicit
      rcases explicit with rfl | rfl | rfl | rfl
      · rw [unique 997 (prime _ p997).1 (by decide) (by decide) p hp 199399 p199399 div (by decide)]
        decide +kernel
      · have lower : 398797999 ≤ p := by
          rwa [unique 199399 (prime _ p199399).1 (by decide) (by decide) p hp r199399 hr199399 div rd199399]
        exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
      · have equal := unique 199999 (prime _ p199999).1 (by decide) (by decide)
          p hp r199999 hr199999 div rd199999
        have lower : 102399487 ≤ p := by omega
        exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
      · obtain ⟨s, hs, sd, cases⟩ := five_odd_four_29179_1310719_large_supplier_cases
          prime balance no2mod3 no313 fourDvd classified present163819 hq
        rw [←unique 1310719 (prime _ hq).1 (by decide) (by decide) p hp s hs div sd] at cases
        rcases cases with rfl | later
        · decide +kernel
        · have lower : 26214379 ≤ p := by omega
          exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
    · obtain ⟨⟨d, k⟩, selected, equal⟩ := Finset.mem_image.mp computed
      dsimp at equal
      subst d
      have lower := five_odd_four_29179_large_root_supplier_floor prime balance no2mod3 no313
        classified present163819 hq hp div selected
      have admissible := eachFloor _ selected
      exact directed_profile_charge_at restricted admissible.1 lower admissible.2
  exact excludes_using_reweighted_profile_29179 restricted (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => by decide +kernel) (fun _ => by decide +kernel)
    (tight_root_bound noRoots.1 noRoots.2) prime balance
    odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
    source2539 source8191 source19477 absent supplierCharges
    (five_odd_four_deep_chain_default_2539_charge restricted (by decide +kernel) (by decide +kernel)
      prime balance no2mod3 core) charge31981 chargeExtra

end Erdos1052.ForcedCore
