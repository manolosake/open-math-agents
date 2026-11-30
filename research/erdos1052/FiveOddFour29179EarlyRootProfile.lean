import research.erdos1052.FiveOddFour29179Requires524221
import research.erdos1052.FiveOddFour29179CompositeRootFilter
import research.erdos1052.FiveOddFour29179LargeShiftChain

/-! At least two of the three large roots occur in the 29179 branch without 131071. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

namespace Early29179Profile

open No524221Profile (supplierFloor)

def rejected : Finset ℕ := {799999, 1310719, 49980001, 10485751, 26214379}

private def candidateList : List ℕ :=
  [3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313, 397, 487, 499, 823, 997, 1249, 1279,
   1459, 1999, 2539, 2557, 4999, 5119, 8191, 9739, 12703, 12799, 15991, 19477, 20479, 24979,
   29179, 31249, 31981, 41149, 49957, 49999, 51199, 62497, 79999, 81919, 102397, 126949, 127849,
   163819, 199399, 199999, 204793, 255847, 329191, 389539, 409579, 524287, 623263, 635149,
   639949, 655351, 819157, 999979, 1023949, 1048573, 1249939, 1249999, 1316767, 1999957,
   2497849, 2499949, 2499997, 2620927, 3124999, 3276799, 3291919, 3999949, 4095199, 4095799,
   4986103, 4999759, 4999999, 5081191, 5242807, 7812499, 8190397, 9999511, 9999991, 10485613,
   12465259, 12499999, 12702979, 12798979, 13107019, 14939647, 15878749, 16380799, 16382719,
   16383139, 16383439, 16459549, 16777183, 19999981, 19999999, 20478949, 20479999, 25577983,
   25594999, 26213023, 26213119, 26335279, 31163149, 31757449, 31757497, 32766367, 32767549,
   39998071, 39999499, 40623679, 40649599, 40911679, 40957897, 40957999, 42136447, 49860991,
   49861039, 51195919, 51197449, 52670557]

def candidates : Finset ℕ := candidateList.toFinset

set_option maxRecDepth 16000 in
theorem candidates_eq :
    candidates =
      (oddFour29179LowSupportWithout131071 ∪ {163819} ∪ oddFour29179CandidatesToProfileCutoff true) \ rejected := by
  decide +kernel

def fixed : Finset ℕ := oddFour29179LowSupportWithout131071 ∪ {163819, 1249999}

private def tightened : List ParentWeight :=
  [⟨19, 0, 194560000/186745587⟩, ⟨31, 0, 892800031/876462750⟩, ⟨37, 0, 189440000/186745587⟩, ⟨61,
   0, 1756800061/1752925500⟩, ⟨73, 0, 186880000/186745587⟩, ⟨487, 0, 14025600487/14023404000⟩,
   ⟨499, 0, 199600000/199398999⟩, ⟨997, 0, 199400000/199398999⟩, ⟨1459, 0, 186752000/186745587⟩,
   ⟨4999, 0, 799840000/799839987⟩, ⟨5119, 0, 262092800/262092699⟩, ⟨8191, 0,
   262112000/262110399⟩, ⟨9739, 0, 280483209739/280468080000⟩, ⟨19477, 0,
   560937619477/560936160000⟩, ⟨29179, 0, 186745600/186745587⟩, ⟨49999, 0,
   7999840000/7999827999⟩, ⟨51199, 0, 163836800/163834389⟩, ⟨79999, 0, 40959488000/40959477759⟩,
   ⟨102397, 0, 163835200/163834389⟩, ⟨163819, 0, 262110400/262110399⟩, ⟨199399, 0,
   199399000/199398999⟩, ⟨199999, 0, 51199744/51199743⟩, ⟨204793, 0, 163834400/163834389⟩,
   ⟨389539, 0, 28800001/28800000⟩, ⟨623263, 0, 17949975023263/17949970800000⟩, ⟨999979, 0,
   7999832000/7999827999⟩, ⟨1023949, 0, 16383184/16383183⟩, ⟨1249999, 0, 99999920/99999879⟩,
   ⟨1316767, 0, 28800001/28800000⟩, ⟨1999957, 0, 7999828000/7999827999⟩, ⟨2499949, 0,
   28800001/28800000⟩, ⟨2499997, 0, 99999880/99999879⟩, ⟨2620927, 0, 262092700/262092699⟩,
   ⟨3124999, 0, 312499900/312499899⟩, ⟨3276799, 0, 32767990/32767989⟩, ⟨3291919, 0,
   28800001/28800000⟩, ⟨3999949, 0, 40959477760/40959477759⟩, ⟨4095199, 0,
   1310463680/1310463519⟩, ⟨4095799, 0, 28800001/28800000⟩, ⟨4986103, 0, 28800001/28800000⟩,
   ⟨4999759, 0, 19999036/19999035⟩, ⟨4999999, 0, 799999840/799999839⟩, ⟨7812499, 0,
   31999995904/31999995903⟩, ⟨8190397, 0, 1310463520/1310463519⟩, ⟨9999991, 0,
   204799815680/204799805439⟩, ⟨12465259, 0, 28800001/28800000⟩, ⟨12499999, 0,
   7812499375/7812499374⟩, ⟨12702979, 0, 28800001/28800000⟩, ⟨13107019, 0, 28800001/28800000⟩,
   ⟨14939647, 0, 373491175/373491174⟩, ⟨16380799, 0, 28800001/28800000⟩, ⟨16382719, 0,
   28800001/28800000⟩, ⟨16383439, 0, 163834390/163834389⟩, ⟨16777183, 0, 28800001/28800000⟩,
   ⟨19999981, 0, 204799805440/204799805439⟩, ⟨19999999, 0, 319999984/319999983⟩, ⟨20479999, 0,
   204799990/204799989⟩, ⟨25577983, 0, 28800001/28800000⟩, ⟨25594999, 0, 28800001/28800000⟩,
   ⟨26213023, 0, 28800001/28800000⟩, ⟨26213119, 0, 28800001/28800000⟩, ⟨49860991, 0,
   311631193750/311631193749⟩, ⟨63987199, 0, 1599679975/1599679974⟩]

def rows : List ParentWeight := tightened ++ rowsWith4999Cap

def special : Finset ℕ :=
  oddFourDeepChainAt29179Special ∪ (rows.map ParentWeight.prime).toFinset

private theorem contains_base : oddFourDeepChainAt29179Special ⊆ special := Finset.subset_union_left

set_option maxRecDepth 16000 in
private theorem tightened_range : ∀ row∈tightened, 1≤row.cap ∧ row.cap≤potential row.prime := by
  decide +kernel

theorem checked : directedProfileOK special (oddFourHigh1459Edge 11) rows = true := by
  apply List.all_eq_true.mpr
  intro row member
  have inSpecial : row.prime∈special :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, member, rfl⟩))
  have bounds : 1≤row.cap ∧ row.cap≤potential row.prime := by
    rcases List.mem_append.mp member with patched | previous
    · exact tightened_range row patched
    · have old := of_decide_eq_true (List.all_eq_true.mp rowsWith4999Cap_checked row previous)
      exact ⟨old.1, old.2.1⟩
  exact decide_eq_true ⟨bounds.1, bounds.2, fun outside => (outside inSpecial).elim⟩

set_option maxRecDepth 16000 in
private theorem tightened_le : ∀ row∈tightened, row.cap≤profileWeight rowsWith4999Cap row.prime := by
  decide +kernel

private theorem weight_le (p : ℕ) : profileWeight rows p≤profileWeight rowsWith4999Cap p := by
  unfold rows profileWeight
  rw [List.find?_append]
  cases found : tightened.find? (fun row => row.prime == p) with
  | none => simp
  | some row =>
    have equal : row.prime=p := by
      simpa using List.find?_some (p := fun entry : ParentWeight => entry.prime == p) found
    exact equal ▸ tightened_le row (List.mem_of_find?_eq_some found)

set_option maxRecDepth 24000 in
theorem special_in_cutoff : ∀ q∈special, q≠63987199 → q≤57600000 := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem fixed_in_cutoff : ∀ q∈fixed, q≤57600000 := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem slot_caps : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1 := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem inner_charges_checked :
    candidateList.all (fun p =>
      candidateList.all (fun q =>
        if q∣p+1 then decide (abundance p*profileWeight rows p≤profileWeight rows q) else true)) = true := by
  decide +kernel

theorem inner_charge {p q : ℕ} (hp : p∈candidates) (hq : q∈candidates) (divides : q∣p+1) :
    abundance p*profileWeight rows p≤profileWeight rows q := by
  have first := List.all_eq_true.mp inner_charges_checked p (List.mem_toFinset.mp hp)
  have result := List.all_eq_true.mp first q (List.mem_toFinset.mp hq)
  rw [if_pos divides] at result
  exact of_decide_eq_true result

def tailFloor (q : ℕ) : ℕ :=
  max 57600001 (max (2*q-1) (max (supplierFloor q) (if q=163819 then 524220799 else 0)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem tail_caps : ∀ q∈candidates,
    q=3 ∨ q=313 ∨ q=4999 ∨ (∃ r∈fixed, q∣r+1) ∨ terminalFactor (tailFloor q)≤profileWeight rows q := by
  decide +kernel

private def missingLargeRoot (without1249999 : Bool) : ℕ :=
  if without1249999 then 1249999 else 799999

private def remainingLargeRoot (without1249999 : Bool) : ℕ :=
  if without1249999 then 799999 else 1249999

private def rejectedFor (without1249999 late : Bool) : Finset ℕ :=
  let base :=
    if without1249999 then {1249999, 1310719, 49980001, 10485751, 26214379, 2499997, 9999991}
    else rejected
  if late then insert 13105549 (insert 20968879 base) else base

private def candidateListFor (without1249999 late : Bool) : List ℕ :=
  let base :=
    if without1249999 then
      799999 :: candidateList.filter (fun p => decide (p≠1249999 ∧ p≠2499997 ∧ p≠9999991))
    else candidateList
  if late then 262111 :: 524221 :: base.filter (fun p => p != 163819) else base

private def candidatesFor (without1249999 late : Bool) : Finset ℕ :=
  (candidateListFor without1249999 late).toFinset

private def earlyMember (late : Bool) : Finset ℕ := if late then ∅ else {163819}

set_option maxRecDepth 16000 in
private theorem candidates_eq_for (without1249999 late : Bool) :
    candidatesFor without1249999 late =
      (oddFour29179LowSupportWithout131071 ∪ earlyMember late ∪
        oddFour29179CandidatesToProfileCutoff (!late)) \ rejectedFor without1249999 late := by
  cases late <;> cases without1249999 <;> decide +kernel

private def fixedFor (without1249999 late : Bool) : Finset ℕ :=
  oddFour29179LowSupportWithout131071 ∪
    (if late then {262111, 524221, remainingLargeRoot without1249999}
     else {163819, remainingLargeRoot without1249999})

private def cap799999 : ParentWeight := ⟨799999, 0, 199999750/199999749⟩

private def earlyRowsFor (without1249999 : Bool) : List ParentWeight :=
  if without1249999 then cap799999 :: rows else rows

private def earlySpecialFor (without1249999 : Bool) : Finset ℕ :=
  if without1249999 then insert 799999 special else special

private def latePatches : List ParentWeight :=
  [⟨31, 0, 39680000/38953899⟩, ⟨61, 0, 39040000/38953899⟩, ⟨487, 0, 38960000/38953899⟩,
   ⟨8191, 0, 209689600/209688399⟩, ⟨9739, 0, 38956000/38953899⟩,
   ⟨19477, 0, 38954000/38953899⟩, ⟨262111, 0, 209688800/209688399⟩,
   ⟨389539, 0, 38953900/38953899⟩, ⟨524221, 0, 209688400/209688399⟩]

private def rowsFor (without1249999 late : Bool) : List ParentWeight :=
  if late then latePatches ++ earlyRowsFor without1249999 else earlyRowsFor without1249999

private def specialFor (without1249999 late : Bool) : Finset ℕ :=
  if late then earlySpecialFor without1249999 ∪ (latePatches.map ParentWeight.prime).toFinset
  else earlySpecialFor without1249999

private theorem contains_base_for (without1249999 late : Bool) :
    oddFourDeepChainAt29179Special ⊆ specialFor without1249999 late := by
  have initial : oddFourDeepChainAt29179Special ⊆ earlySpecialFor without1249999 := by
    cases without1249999
    · exact contains_base
    · exact contains_base.trans (Finset.subset_insert _ _)
  cases late
  · exact initial
  · exact fun _ h => Finset.mem_union_left _ (initial h)

private theorem early_checked_for (without1249999 : Bool) :
    directedProfileOK (earlySpecialFor without1249999) (oddFourHigh1459Edge 11) (earlyRowsFor without1249999) = true := by
  cases without1249999
  · exact checked
  · exact directed_profile_cons_special (entry:=cap799999)
      (directed_profile_of_more_special checked (Finset.subset_insert (s:=special) 799999))
      (by change 799999 ∈ insert 799999 special; exact Finset.mem_insert_self _ _)
      (by decide +kernel) (by decide +kernel)

private theorem late_patches_checked (without1249999 : Bool) :
    ∀ row∈latePatches, 1≤row.cap ∧ row.cap≤profileWeight (earlyRowsFor without1249999) row.prime := by
  cases without1249999 <;> decide +kernel

private theorem late_weight_le (without1249999 : Bool) (p : ℕ) :
    profileWeight (latePatches ++ earlyRowsFor without1249999) p≤profileWeight (earlyRowsFor without1249999) p := by
  unfold profileWeight
  rw [List.find?_append]
  cases found : latePatches.find? (fun row => row.prime == p) with
  | none => simp
  | some row =>
    have equal : row.prime=p := by
      simpa using List.find?_some (p := fun entry : ParentWeight => entry.prime == p) found
    exact equal ▸ (late_patches_checked without1249999 row (List.mem_of_find?_eq_some found)).2

private theorem checked_for (without1249999 late : Bool) :
    directedProfileOK (specialFor without1249999 late) (oddFourHigh1459Edge 11)
      (rowsFor without1249999 late) = true := by
  cases late
  · exact early_checked_for without1249999
  · apply List.all_eq_true.mpr
    intro row member
    rcases List.mem_append.mp member with updated | previous
    · have bounds := late_patches_checked without1249999 row updated
      have specialMem : row.prime∈specialFor without1249999 true :=
        Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, updated, rfl⟩))
      exact decide_eq_true ⟨bounds.1,
        bounds.2.trans (seededProfile_bounds (directed_profile_ranges (early_checked_for without1249999)) _).2,
        fun outside => (outside specialMem).elim⟩
    · have old := of_decide_eq_true (List.all_eq_true.mp (early_checked_for without1249999) row previous)
      exact decide_eq_true ⟨old.1, old.2.1, fun outside =>
        (windowValue_le_of_weights_le (late_weight_le without1249999)
          (oddFourHigh1459Edge 11 row.prime) row.width row.prime).trans
          (old.2.2 (fun h => outside (Finset.mem_union_left _ h)))⟩

private theorem weight_le_for (without1249999 late : Bool) (p : ℕ) :
    profileWeight (rowsFor without1249999 late) p≤profileWeight rowsWith4999Cap p := by
  have initial : profileWeight (earlyRowsFor without1249999) p≤profileWeight rowsWith4999Cap p := by
    cases without1249999
    · exact weight_le p
    · exact (profileWeight_cons_le (entry:=cap799999) (rows:=rows) (by decide +kernel) p).trans (weight_le p)
  cases late
  · exact initial
  · exact (late_weight_le without1249999 p).trans initial

set_option maxRecDepth 24000 in
private theorem special_in_cutoff_for (without1249999 late : Bool) :
    ∀ q∈specialFor without1249999 late, q≠63987199 → q≤57600000 := by
  cases late <;> cases without1249999 <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem fixed_in_cutoff_for (without1249999 late : Bool) :
    ∀ q∈fixedFor without1249999 late, q≤57600000 := by
  cases late <;> cases without1249999 <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem slot_caps_for (without1249999 late : Bool) : ∀ s∈oddFourHigh1459Slots,
    abundance s.2*profileWeight (rowsFor without1249999 late) s.2≤profileWeight (rowsFor without1249999 late) s.1 := by
  cases late <;> cases without1249999 <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private theorem inner_charges_checked_for (without1249999 late : Bool) :
    (candidateListFor without1249999 late).all (fun p =>
      (candidateListFor without1249999 late).all (fun q =>
        if q∣p+1 then decide (abundance p*profileWeight (rowsFor without1249999 late) p≤
          profileWeight (rowsFor without1249999 late) q) else true)) = true := by
  cases late <;> cases without1249999 <;> decide +kernel

private theorem inner_charge_for {without1249999 late : Bool} {p q : ℕ}
    (hp : p∈candidatesFor without1249999 late) (hq : q∈candidatesFor without1249999 late) (divides : q∣p+1) :
    abundance p*profileWeight (rowsFor without1249999 late) p≤profileWeight (rowsFor without1249999 late) q := by
  have first := List.all_eq_true.mp (inner_charges_checked_for without1249999 late) p (List.mem_toFinset.mp hp)
  have result := List.all_eq_true.mp first q (List.mem_toFinset.mp hq)
  rw [if_pos divides] at result
  exact of_decide_eq_true result

private def extendedTailFloor (q : ℕ) : ℕ :=
  max (tailFloor q) (max (if q=524221 then 419376799 else 0) (if q=389539 then 77907799 else 0))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem tail_caps_for (without1249999 late : Bool) : ∀ q∈candidatesFor without1249999 late,
    q=3 ∨ q=313 ∨ q=4999 ∨ (∃ r∈fixedFor without1249999 late, q∣r+1) ∨
      terminalFactor (extendedTailFloor q)≤profileWeight (rowsFor without1249999 late) q := by
  cases late <;> cases without1249999 <;> decide +kernel

private def excludedRootsFor (without1249999 : Bool) : Finset ℕ := {missingLargeRoot without1249999, 1310719}

private def binaryWidth (without1249999 late : Bool) : ℕ :=
  if without1249999 && !late then 28 else 26

private def reweighted : Finset (ℕ × ℕ) :=
  {(2,1), (2,3), (2,9), (3,4), (3,8), (4,5), (4,7), (5,0), (5,8), (6,5), (6,7), (7,4), (8,5),
   (8,7), (10,1), (11,2), (13,0), (15,4), (17,2), (18,1)}

private def root (v : ℕ × ℕ) : ℕ := 2^v.1*5^v.2-1

private theorem reweighted_prime {v : ℕ × ℕ} (mem : v∈reweighted) : (root v).Prime := by
  simp only [reweighted, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [root]

private theorem reweighted_geometry : ∀ v∈reweighted,
    Odd (v.1+v.2) ∧ root v≤57600000 ∧ keepWithout131071 (root v)=true ∧ root v∉CompositeRootsAt29179.excluded := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
private theorem root_bound_for {P : Finset ℕ} (without1249999 late : Bool) (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (noLargeRoot : missingLargeRoot without1249999∉P) (no1310719 : 1310719∉P) :
    OddFourHigh1459RootBound P (rowsFor without1249999 late) 131071 57600000 (binaryWidth without1249999 late) 13 37
      (directedRootTailFactor (binaryWidth without1249999 late) 13) := by
  let rejectedRoots := excludedRootsFor without1249999
  let removed := rejectedRoots ∪ CompositeRootsAt29179.excluded
  let selected := reweighted ∪ CompositeRootsAt29179.indices
  let earlier : ℚ := ∏ v∈reweighted, abundance (root v)*profileWeight rowsWith4999Cap (root v)
  let refined : ℚ := ∏ v∈reweighted,
    if root v∈rejectedRoots then 1 else abundance (root v)*profileWeight (rowsFor without1249999 late) (root v)
  have absent : ∀ p∈removed, p∉P := by
    intro p mem
    rcases Finset.mem_union.mp mem with missing | composite
    · rcases Finset.mem_insert.mp missing with rfl | rest
      · exact noLargeRoot
      · exact (Finset.mem_singleton.mp rest).symm ▸ no1310719
    · exact CompositeRootsAt29179.absent prime p composite
  have independent : Disjoint reweighted CompositeRootsAt29179.indices := by decide +kernel
  have subset : selected⊆rectangle29179 :=
    Finset.union_subset (by decide) CompositeRootsAt29179.indices_subset
  have oldReweighted : (∏ v∈reweighted, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = earlier := by
    apply Finset.prod_congr rfl
    intro v mem
    obtain ⟨parity, small, retained, _⟩ := reweighted_geometry v mem
    exact root_entry_weight (p:=root v) rfl parity small (reweighted_prime mem) retained
  have oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = earlier * CompositeRootsAt29179.unfilteredProduct := by
    rw [Finset.prod_union independent, oldReweighted, CompositeRootsAt29179.unfiltered_product]
  have newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 (highRootFilter removed)
      (rowsFor without1249999 late) v.1 v.2) = refined := by
    rw [Finset.prod_union independent, CompositeRootsAt29179.filtered_product, mul_one]
    apply Finset.prod_congr rfl
    intro v mem
    obtain ⟨parity, small, retained, notComposite⟩ := reweighted_geometry v mem
    by_cases dropped : root v∈rejectedRoots
    · have removedNow : root v∈removed := Finset.mem_union_left _ dropped
      change (if highRootFilter removed (root v) then directedRootFactorAt 57600000 (rowsFor without1249999 late) v.1 v.2 else 1) =
        if root v∈rejectedRoots then 1 else abundance (root v)*profileWeight (rowsFor without1249999 late) (root v)
      simp [highRootFilter, removedNow, dropped]
    · have retainedNow : highRootFilter removed (root v) = true := by
        simp [highRootFilter, retained, removed, dropped, notComposite]
      simpa only [if_neg dropped] using
        (root_entry_weight (rows:=rowsFor without1249999 late) (p:=root v) rfl parity small (reweighted_prime mem) retainedNow)
  have oldPositive : 0 < earlier * CompositeRootsAt29179.unfilteredProduct :=
    mul_pos (by decide +kernel) CompositeRootsAt29179.unfiltered_product_pos
  have refinedNonnegative : 0≤refined := by
    cases late <;> cases without1249999 <;> decide +kernel
  cases late
  · cases without1249999
    · exact reweighted_root_bound_with_filter absent contains_base checked weight_le (by decide +kernel)
        subset oldSelected newSelected oldPositive refinedNonnegative (by decide +kernel)
    · exact reweighted_root_bound_with_extended_rectangle absent (contains_base_for true false)
        (checked_for true false) (weight_le_for true false) (by decide +kernel)
        subset oldSelected newSelected oldPositive refinedNonnegative (by decide +kernel)
  · cases without1249999
    · exact reweighted_root_bound_with_filter absent (contains_base_for false true)
        (checked_for false true) (weight_le_for false true) (by decide +kernel)
        subset oldSelected newSelected oldPositive refinedNonnegative (by decide +kernel)
    · exact reweighted_root_bound_with_filter absent (contains_base_for true true)
        (checked_for true true) (weight_le_for true true) (by decide +kernel)
        subset oldSelected newSelected oldPositive refinedNonnegative (by decide +kernel)

theorem root_bound {P : Finset ℕ} (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (no799999 : 799999∉P) (no1310719 : 1310719∉P) :
    OddFourHigh1459RootBound P rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) :=
  root_bound_for false false prime no799999 no1310719

end Early29179Profile

open Early29179Profile

private theorem short8191_supplier_floor {a e p q : ℕ} {P : Finset ℕ}
    (prime : ∀ r∈P,r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r∈P,(r+1))=2^(a+1)*5^e*(∏ r∈P,r))
    (no2mod3 : ∀ r∈P,r%3≠2) (no313 : ∀ r∈P,¬313∣r+1)
    (classified : P.filter (fun r => r<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun r => r∈P))
    (short : 163819∈P ∨ 262111∈P) (hp : p∈P) (hq : q∈P) (divides : q∣p+1) :
    No524221Profile.supplierFloor q≤p := by
  unfold No524221Profile.supplierFloor
  cases found : oddFour29179Short8191SupplierFloors.find? (fun row => row.1 == q) with
  | none => exact Nat.zero_le _
  | some row =>
    have equal : row.1=q := by
      simpa using List.find?_some (p := fun row : ℕ × ℕ × Finset ℕ => row.1 == q) found
    obtain ⟨r, threshold, witnesses⟩ := row
    dsimp at equal
    subst r
    exact five_odd_four_29179_supplier_floor_with_short_8191 prime balance no2mod3 no313
      classified short hp hq divides (List.mem_of_find?_eq_some found)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem large_root_pair_excluded {a e : ℕ} {P : Finset ℕ} (without1249999 late : Bool)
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
    (absent : 131071∉P) (phase : if late then 163819∉P else 163819∈P)
    (noLargeRoot : missingLargeRoot without1249999∉P) (missing1310719 : 1310719∉P) : False := by
  have options := five_odd_four_29179_one_of_two_large_roots_if_131071_absent prime balance
    odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 absent
  have remaining : remainingLargeRoot without1249999∈P := by
    cases without1249999
    · exact options.resolve_left noLargeRoot
    · exact options.resolve_right noLargeRoot
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have classified := five_odd_four_29179_support_up_to_255847_if_131071_absent prime balance odd a3
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 source19477 absent
  have shortCases := five_odd_four_29179_8191_uses_one_of_two_short_suppliers
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have short : 163819∈P ∨ 262111∈P :=
    shortCases.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have lateMembers (isLate : late=true) : 262111∈P ∧ 524221∈P := by
    have noEarly : 163819∉P := by simpa only [isLate, if_true] using phase
    exact ⟨short.resolve_left noEarly,
      five_odd_four_29179_has_524221_if_131071_163819_absent prime balance odd a3 no2mod3
        minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
        source8191 source19477 absent noEarly⟩
  have fixedMem : fixedFor without1249999 late⊆P := by
    intro q hq
    rcases Finset.mem_union.mp hq with low | added
    · exact (Finset.mem_filter.mp (classified.symm ▸ Finset.mem_union_left _ low)).1
    · cases late
      · change q∈({163819, remainingLargeRoot without1249999} : Finset ℕ) at added
        simp only [Finset.mem_insert, Finset.mem_singleton] at added
        rcases added with rfl | rfl
        · exact phase
        · exact remaining
      · change q∈({262111, 524221, remainingLargeRoot without1249999} : Finset ℕ) at added
        simp only [Finset.mem_insert, Finset.mem_singleton] at added
        rcases added with rfl | rfl | rfl
        · exact (lateMembers rfl).1
        · exact (lateMembers rfl).2
        · exact remaining
  obtain ⟨close, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have cases4999 {p : ℕ} (hp : p∈P) (div : 4999∣p+1) :=
    five_odd_four_29179_4999_supplier_cases_with_199399 prime balance no2mod3 no313 required
      (fixedMem (by cases late <;> cases without1249999 <;> decide +kernel) : 199399∈P) hp div
  have blocked1310719 {p : ℕ} (hp : p∈P) (div : 1310719∣p+1) : False :=
    missing1310719 (close 1310719 (by norm_num) (by decide) (by decide) p hp div)
  have blocked1249999 {p : ℕ} (hp : p∈P) (div : 1249999∣p+1) (absent1249999 : 1249999∉P) : False :=
    absent1249999 (close 1249999 (by norm_num) (by decide) (by decide) p hp div)
  have blocked49980001 : 49980001∉P := by
    intro hp
    have possibilities := cases4999 hp (by decide)
    omega
  have notRejectedEarly (p : ℕ) (mem : p∈rejectedFor without1249999 false) : p∉P := by
    cases without1249999
    · change p∈({799999, 1310719, 49980001, 10485751, 26214379} : Finset ℕ) at mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · exact noLargeRoot
      · exact missing1310719
      · exact blocked49980001
      · exact fun hp => blocked1310719 hp (by decide)
      · exact fun hp => blocked1310719 hp (by decide)
    · change p∈({1249999, 1310719, 49980001, 10485751, 26214379, 2499997, 9999991} : Finset ℕ) at mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact noLargeRoot
      · exact missing1310719
      · exact blocked49980001
      · exact fun hp => blocked1310719 hp (by decide)
      · exact fun hp => blocked1310719 hp (by decide)
      · exact fun hp => blocked1249999 hp (by decide) noLargeRoot
      · exact fun hp => blocked1249999 hp (by decide) noLargeRoot
  have blockedAlternative262111 (isLate : late=true) {p : ℕ}
      (different : p≠524221) (div : 262111∣p+1) : p∉P := by
    intro hp
    obtain ⟨p262111, p524221⟩ := lateMembers isLate
    have equal := unique 262111 (prime _ p262111).1 (by decide) (by decide)
      p hp 524221 p524221 div (by decide)
    exact different equal
  have notRejected (p : ℕ) (mem : p∈rejectedFor without1249999 late) : p∉P := by
    cases late
    · exact notRejectedEarly p mem
    · change p∈insert 13105549 (insert 20968879 (rejectedFor without1249999 false)) at mem
      rcases Finset.mem_insert.mp mem with rfl | more
      · exact blockedAlternative262111 rfl (by decide) (by decide)
      rcases Finset.mem_insert.mp more with rfl | previous
      · exact blockedAlternative262111 rfl (by decide) (by decide)
      · exact notRejectedEarly p previous
  have supportSide : decide (163819∈P)= !late := by
    cases late
    · exact decide_eq_true phase
    · exact decide_eq_false phase
  have supported {p : ℕ} (hp : p∈P) (small : p≤57600000) : p∈candidatesFor without1249999 late := by
    rw [candidates_eq_for]
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => notRejected p h hp⟩
    by_cases low : p<255848
    · have old := classified ▸ Finset.mem_filter.mpr ⟨hp, low⟩
      rcases Finset.mem_union.mp old with left | right
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ left)
      · have equal := Finset.mem_singleton.mp (Finset.mem_filter.mp right).1
        subst p
        cases late
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        · exact (phase hp).elim
    · have high := five_odd_four_29179_support_to_profile_cutoff prime balance no2mod3 no313
        classified short hp (by omega) small
      exact Finset.mem_union_right _ (by simpa only [supportSide] using high)
  have restricted : directedProfileOK (specialFor without1249999 late) (oddFourHigh1459Edge 131071) (rowsFor without1249999 late) = true :=
    directed_profile_of_restricting_edges (checked_for without1249999 late) (fun _ _ h => high1459_edge_to_11 h)
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  have charge63987199 {p : ℕ} (hp : p∈P) (hq : 63987199∈P) (div : 63987199∣p+1) :
      abundance p*profileWeight (rowsFor without1249999 late) p≤profileWeight (rowsFor without1249999 late) 63987199 := by
    have lower : 3199359949≤p :=
      short8191_supplier_floor prime balance no2mod3 no313 classified short hp hq div
    exact directed_profile_charge_at restricted (by decide) lower (by cases late <;> cases without1249999 <;> decide +kernel)
  have charge {p q : ℕ} (hp : p∈P) (hq : q∈P) (qSmall : q≤57600000) (div : q∣p+1) :
      abundance p*profileWeight (rowsFor without1249999 late) p≤profileWeight (rowsFor without1249999 late) q := by
    by_cases small : p≤57600000
    · exact inner_charge_for (supported hp small) (supported hq qSmall) div
    rcases tail_caps_for without1249999 late q (supported hq qSmall) with rfl | rfl | rfl | ⟨r, hr, dr⟩ | cap
    · exact (no2mod3 p hp (by omega)).elim
    · exact (no313 p hp div).elim
    · rcases cases4999 hp div with rfl | lower
      · cases late <;> cases without1249999 <;> decide +kernel
      · exact directed_profile_charge_at restricted (by decide) lower (by cases late <;> cases without1249999 <;> decide +kernel)
    · have q5 : q∉({5} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        rintro rfl
        exact no2mod3 5 hq (by decide)
      have same := unique q (prime q hq).1 (prime q hq).2 q5 p hp r (fixedMem hr) div dr
      exact (small (same.symm ▸ fixed_in_cutoff_for without1249999 late r hr)).elim
    · have size := child_size (prime p hp).1 (prime p hp).2 (prime q hq).1 (prime q hq).2
        (by simpa only [Nat.add_comm 1 p] using div)
      have checkedFloor := short8191_supplier_floor prime balance no2mod3 no313
        classified short hp hq div
      have extra : (if q=163819 then 524220799 else 0)≤p := by
        split
        · rename_i equal
          subst q
          obtain ⟨r, hr, dr, options⟩ :=
            five_odd_four_29179_163819_large_supplier_cases prime balance a3 no2mod3 no313 fourDvd classified hq
          have same := unique 163819 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr
          omega
        · exact Nat.zero_le _
      have floor524221 : (if q=524221 then 419376799 else 0)≤p := by
        split
        · rename_i equal
          subst q
          obtain ⟨r, hr, dr, options⟩ :=
            five_odd_four_29179_524221_next_supplier_cases prime balance odd a3 no2mod3 no313 fourDvd
              classified short hq
          have same := unique 524221 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr
          omega
        · exact Nat.zero_le _
      have floor389539 : (if q=389539 then 77907799 else 0)≤p := by
        split
        · rename_i equal
          subst q
          have p9739 : 9739∈P := fixedMem (by cases late <;> cases without1249999 <;> decide +kernel)
          obtain ⟨r, hr, dr, options⟩ :=
            five_odd_four_389539_refined_supplier_cases prime balance a3 fourDvd no2mod3 core p9739 hq
          have same := unique 389539 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr
          omega
        · exact Nat.zero_le _
      have lower : extendedTailFloor q≤p :=
        max_le (max_le (by omega) (max_le (by omega) (max_le checkedFloor extra))) (max_le floor524221 floor389539)
      exact directed_profile_charge_at restricted (by unfold extendedTailFloor tailFloor; omega) lower cap
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (sq : q∈specialFor without1249999 late)
      (_ : q∉oddFourHigh1459Special) (div : q∣1+p) :
      abundance p*profileWeight (rowsFor without1249999 late) p≤profileWeight (rowsFor without1249999 late) q := by
    have divides : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases equal : q=63987199
    · subst q
      exact charge63987199 hp hq divides
    · exact charge hp hq (special_in_cutoff_for without1249999 late q sq equal) divides
  have aLower := five_odd_four_core_binary_exponent_at_least_37 (by omega : 0<a) prime balance core
  exact five_odd_four_high1459_excludes_with_root_bound_sized (by decide) restricted (slot_caps_for without1249999 late)
    (by cases late <;> cases without1249999 <;> decide) (by decide) le_rfl aLower
    (root_bound_for without1249999 late prime noLargeRoot missing1310719)
    prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    (by norm_num) (by decide) (by decide) absent
    (fun _ hp d _ => charge hp (fixedMem (by cases late <;> cases without1249999 <;> decide +kernel)) (by decide) d)
    (fun _ hp d _ => charge hp p1459 (by decide) d) chargeExtra

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem five_odd_four_29179_early_large_root_alternatives {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (early : 163819∈P) : 799999∈P ∨ (1249999∈P ∧ 1310719∈P) := by
  by_cases p799999 : 799999∈P
  · exact Or.inl p799999
  have p1249999 := (five_odd_four_29179_one_of_two_large_roots_if_131071_absent prime balance
    odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 absent).resolve_left p799999
  refine Or.inr ⟨p1249999, ?_⟩
  by_contra no1310719
  exact large_root_pair_excluded false false prime balance odd a3 no2mod3 minimum emin
      four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
      source8191 source19477 absent early p799999 no1310719

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem five_odd_four_29179_early_two_of_three_large_roots {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (early : 163819∈P) :
    (799999∈P ∧ 1249999∈P) ∨ (799999∈P ∧ 1310719∈P) ∨ (1249999∈P ∧ 1310719∈P) := by
  by_cases p1310719 : 1310719∈P
  · have existing := five_odd_four_29179_one_of_two_large_roots_if_131071_absent prime balance
      odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
      source2557 source2539 source8191 source19477 absent
    rcases existing with p799999 | p1249999
    · exact Or.inr (Or.inl ⟨p799999, p1310719⟩)
    · exact Or.inr (Or.inr ⟨p1249999, p1310719⟩)
  · left
    constructor
    · by_contra no799999
      exact large_root_pair_excluded false false prime balance odd a3 no2mod3 minimum emin
        four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
        source8191 source19477 absent early no799999 p1310719
    · by_contra no1249999
      exact large_root_pair_excluded true false prime balance odd a3 no2mod3 minimum emin
        four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
        source8191 source19477 absent early no1249999 p1310719

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem five_odd_four_29179_two_of_three_large_roots_if_131071_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) :
    (799999∈P ∧ 1249999∈P) ∨ (799999∈P ∧ 1310719∈P) ∨ (1249999∈P ∧ 1310719∈P) := by
  by_cases p1310719 : 1310719∈P
  · have existing := five_odd_four_29179_one_of_two_large_roots_if_131071_absent prime balance
      odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
      source2557 source2539 source8191 source19477 absent
    rcases existing with p799999 | p1249999
    · exact Or.inr (Or.inl ⟨p799999, p1310719⟩)
    · exact Or.inr (Or.inr ⟨p1249999, p1310719⟩)
  · by_cases early : 163819∈P
    · exact five_odd_four_29179_early_two_of_three_large_roots prime balance odd a3 no2mod3 minimum emin
        four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
        source8191 source19477 absent early
    · left
      constructor
      · by_contra no799999
        exact large_root_pair_excluded false true prime balance odd a3 no2mod3 minimum emin
          four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
          source8191 source19477 absent early no799999 p1310719
      · by_contra no1249999
        exact large_root_pair_excluded true true prime balance odd a3 no2mod3 minimum emin
          four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
          source8191 source19477 absent early no1249999 p1310719

end Erdos1052.ForcedCore
