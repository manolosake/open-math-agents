import research.erdos1052.FiveOddFour29179ProfileSupport
import research.erdos1052.FiveOddFour29179LargeSupplierFloors

/-! A directed profile for the 29179 branch with 131071, 163819 and 524221 absent. -/

namespace Erdos1052.ForcedCore.No524221Profile

def rejected : Finset ℕ := {524221, 623263, 4986103, 12465259, 31163149, 49861039, 49980001}

def candidates : Finset ℕ :=
  {3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313, 397, 487, 499, 823, 997, 1249, 1279,
   1459, 1999, 2539, 2557, 4999, 5119, 8191, 9739, 12703, 12799, 15991, 19477, 20479, 24979, 29179,
   31249, 31981, 41149, 49957, 49999, 51199, 62497, 79999, 81919, 102397, 126949, 127849, 199399,
   199999, 204793, 255847, 262111, 329191, 389539, 409579, 524287, 635149, 639949, 655351, 799999,
   819157, 999979, 1023949, 1048573, 1249939, 1249999, 1310719, 1316767, 1999957, 2497849, 2499949,
   2499997, 2620927, 3124999, 3276799, 3291919, 3999949, 4095199, 4095799, 4999759, 4999999, 5081191,
   5242807, 7812499, 8190397, 9999511, 9999991, 10485613, 10485751, 12499999, 12702979, 12798979,
   13105549, 13107019, 14939647, 15878749, 16380799, 16382719, 16383139, 16383439, 16459549, 16777183,
   19999981, 19999999, 20478949, 20479999, 20968879, 25577983, 25594999, 26213023, 26213119, 26214379,
   26335279, 31757449, 31757497, 32766367, 32767549, 39998071, 39999499, 40623679, 40649599, 40911679,
   40957897, 40957999, 42136447, 49860991, 51195919, 51197449, 52670557}

set_option maxRecDepth 16000 in
theorem candidates_eq :
    candidates = (oddFour29179LowSupportWithout131071 ∪ oddFour29179CandidatesToProfileCutoff false) \ rejected := by
  decide +kernel

def fixed : Finset ℕ := oddFour29179LowSupportWithout131071 ∪ {262111, 389539}

-- Candidate caps are computed from larger to smaller primes.
private def tightened : List ParentWeight :=
  [⟨19, 0, 194560000/186745587⟩,
   ⟨31, 0, 39680000/38953899⟩,
   ⟨37, 0, 189440000/186745587⟩,
   ⟨61, 0, 39040000/38953899⟩,
   ⟨73, 0, 186880000/186745587⟩,
   ⟨487, 0, 38960000/38953899⟩,
   ⟨499, 0, 199600000/199398999⟩,
   ⟨997, 0, 199400000/199398999⟩,
   ⟨1459, 0, 186752000/186745587⟩,
   ⟨4999, 0, 799840000/799839987⟩,
   ⟨5119, 0, 262092800/262092699⟩,
   ⟨8191, 0, 235900808191/235899888750⟩,
   ⟨9739, 0, 38956000/38953899⟩,
   ⟨19477, 0, 38954000/38953899⟩,
   ⟨29179, 0, 186745600/186745587⟩,
   ⟨49999, 0, 7999840000/7999827999⟩,
   ⟨51199, 0, 163836800/163834389⟩,
   ⟨79999, 0, 40959488000/40959477759⟩,
   ⟨102397, 0, 163835200/163834389⟩,
   ⟨199399, 0, 199399000/199398999⟩,
   ⟨199999, 0, 51199744/51199743⟩,
   ⟨204793, 0, 163834400/163834389⟩,
   ⟨262111, 0, 7548797062111/7548796440000⟩,
   ⟨389539, 0, 38953900/38953899⟩,
   ⟨799999, 0, 199999750/199999749⟩,
   ⟨999979, 0, 7999832000/7999827999⟩,
   ⟨1023949, 0, 16383184/16383183⟩,
   ⟨1249999, 0, 99999920/99999879⟩,
   ⟨1310719, 0, 2621438000/2621437749⟩,
   ⟨1316767, 0, 28800001/28800000⟩,
   ⟨1999957, 0, 7999828000/7999827999⟩,
   ⟨2499949, 0, 28800001/28800000⟩,
   ⟨2499997, 0, 99999880/99999879⟩,
   ⟨2620927, 0, 262092700/262092699⟩,
   ⟨3124999, 0, 312499900/312499899⟩,
   ⟨3276799, 0, 32767990/32767989⟩,
   ⟨3291919, 0, 28800001/28800000⟩,
   ⟨3999949, 0, 40959477760/40959477759⟩,
   ⟨4095199, 0, 1310463680/1310463519⟩,
   ⟨4095799, 0, 28800001/28800000⟩,
   ⟨4999759, 0, 19999036/19999035⟩,
   ⟨4999999, 0, 799999840/799999839⟩,
   ⟨7812499, 0, 31999995904/31999995903⟩,
   ⟨8190397, 0, 1310463520/1310463519⟩,
   ⟨9999991, 0, 204799815680/204799805439⟩,
   ⟨10485751, 0, 2621437750/2621437749⟩,
   ⟨12499999, 0, 7812499375/7812499374⟩,
   ⟨12702979, 0, 28800001/28800000⟩,
   ⟨13105549, 0, 524221960/524221959⟩,
   ⟨13107019, 0, 28800001/28800000⟩,
   ⟨14939647, 0, 373491175/373491174⟩,
   ⟨16380799, 0, 28800001/28800000⟩,
   ⟨16382719, 0, 28800001/28800000⟩,
   ⟨16383439, 0, 163834390/163834389⟩,
   ⟨16777183, 0, 28800001/28800000⟩,
   ⟨19999981, 0, 204799805440/204799805439⟩,
   ⟨19999999, 0, 319999984/319999983⟩,
   ⟨20479999, 0, 204799990/204799989⟩,
   ⟨20968879, 0, 28800001/28800000⟩,
   ⟨25577983, 0, 28800001/28800000⟩,
   ⟨25594999, 0, 28800001/28800000⟩,
   ⟨26213023, 0, 28800001/28800000⟩,
   ⟨26213119, 0, 28800001/28800000⟩,
   ⟨26214379, 0, 28800001/28800000⟩,
   ⟨49860991, 0, 311631193750/311631193749⟩,
   ⟨63987199, 0, 1599679975/1599679974⟩]

def rows : List ParentWeight := tightened ++ rowsWith4999Cap

def special : Finset ℕ :=
  oddFourDeepChainAt29179Special ∪ (rows.map ParentWeight.prime).toFinset

theorem contains_base : oddFourDeepChainAt29179Special ⊆ special :=
  Finset.subset_union_left

set_option maxRecDepth 24000 in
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

set_option maxRecDepth 24000 in
private theorem tightened_le : ∀ row∈tightened, row.cap ≤ profileWeight rowsWith4999Cap row.prime := by
  decide +kernel

theorem weight_le (p : ℕ) : profileWeight rows p ≤ profileWeight rowsWith4999Cap p := by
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

set_option maxRecDepth 24000 in
theorem fixed_in_cutoff : ∀ q∈fixed, q≤57600000 := by
  decide +kernel

set_option maxRecDepth 24000 in
theorem slot_caps : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1 := by
  decide +kernel

def ordinaryPart (p : ℕ) : ℕ := (p+1) / Nat.gcd (p+1) (2^26*5^12)

private def ordinaryDivisors : Finset ℕ :=
  {7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 397, 487, 499, 823, 997, 1249, 1279, 1459,
   1999, 2539, 2557, 5119, 8191, 9739, 12703, 12799, 15991, 19477, 20479, 24979, 29179, 31249, 31981,
   41149, 49957, 49999, 51199, 62497, 79999, 81919, 102397, 126949, 127849, 204793, 262111, 329191,
   389539, 409579, 524287, 635149, 639949, 655351, 819157, 999979, 1023949, 1249939, 1249999, 1310719,
   4095199, 4999759, 5242807, 9999991, 15878749, 20478949, 26335279}

set_option maxRecDepth 16000 in
private theorem ordinary_divisor_prime (q : ℕ) (mem : q∈ordinaryDivisors) : q.Prime := by
  simp only [ordinaryDivisors, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem candidate_charges_checked : ∀ p∈candidates,
    let q := ordinaryPart p
    q=1 ∨ q∈ordinaryDivisors ∧ abundance p*profileWeight rows p ≤ profileWeight rows q := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem candidate_charges (p : ℕ) (mem : p∈candidates) :
    let q := ordinaryPart p
    q=1 ∨ q.Prime ∧ abundance p*profileWeight rows p ≤ profileWeight rows q :=
  (candidate_charges_checked p mem).imp id (fun h => ⟨ordinary_divisor_prime _ h.1, h.2⟩)

def supplierFloor (q : ℕ) : ℕ :=
  match oddFour29179Short8191SupplierFloors.find? (fun row => row.1 == q) with
  | some row => q*row.2.1-1
  | none => 0

def tailFloor (q : ℕ) : ℕ :=
  max 57600001 (max (2*q-1) (max (supplierFloor q) (if q=389539 then 77907799 else 0)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
theorem tail_caps : ∀ q∈candidates,
    q=3 ∨ q=313 ∨ q=4999 ∨ (∃ r∈fixed, q∣r+1) ∨
      terminalFactor (tailFloor q)≤profileWeight rows q := by
  decide +kernel

private def changedRoots : Finset (ℕ × ℕ) :=
  {(2,1), (2,3), (2,9), (3,4), (3,8), (4,5), (4,7), (5,0), (5,8), (6,5), (6,7),
   (7,4), (8,5), (8,7), (10,1), (11,2), (13,0), (15,4), (17,2), (18,1), (24,1)}

private def earlierProduct : ℚ :=
  (8192000/7469823 : ℚ) * (
    (14500000/14456427 : ℚ) * (
    (6250000/6249999 : ℚ) * (
    (32000000/31993599 : ℚ) * (
    (31250000/31249989 : ℚ) * (
    (15000000/14999677 : ℚ) * (
    (30000000/29999963 : ℚ) * (
    (5242880/4986099 : ℚ) * (
    (9375000/9374999 : ℚ) * (
    (14500000/14499927 : ℚ) * (
    (30000000/29999993 : ℚ) * (
    (32000000/31999591 : ℚ) * (
    (14800000/14799981 : ℚ) * (
    (40000000/39999997 : ℚ) * (
    (2048000/2047599 : ℚ) * (
    (32768000/32766877 : ℚ) * (
    (1630208/1629999 : ℚ) * (
    (40960000/40959997 : ℚ) * (
    (2949120/2949119 : ℚ) * (
    (7864320/7864313 : ℚ) * (
    (41943040/41943039 : ℚ)))))))))))))))))))))

set_option maxRecDepth 16000 in
private theorem earlier_selected :
    (∏ v∈changedRoots, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = earlierProduct := by
  have c1 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 2 1 =
      (8192000/7469823 : ℚ) :=
    (root_entry_weight (p:=19) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c2 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 2 3 =
      (14500000/14456427 : ℚ) :=
    (root_entry_weight (p:=499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c3 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 2 9 =
      (6250000/6249999 : ℚ) :=
    (root_entry_weight (p:=7812499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c4 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 3 4 =
      (32000000/31993599 : ℚ) :=
    (root_entry_weight (p:=4999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c5 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 3 8 =
      (31250000/31249989 : ℚ) :=
    (root_entry_weight (p:=3124999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c6 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 4 5 =
      (15000000/14999677 : ℚ) :=
    (root_entry_weight (p:=49999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c7 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 4 7 =
      (30000000/29999963 : ℚ) :=
    (root_entry_weight (p:=1249999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c8 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 5 0 =
      (5242880/4986099 : ℚ) :=
    (root_entry_weight (p:=31) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c9 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 5 8 =
      (9375000/9374999 : ℚ) :=
    (root_entry_weight (p:=12499999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c10 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 6 5 =
      (14500000/14499927 : ℚ) :=
    (root_entry_weight (p:=199999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c11 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 6 7 =
      (30000000/29999993 : ℚ) :=
    (root_entry_weight (p:=4999999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c12 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 7 4 =
      (32000000/31999591 : ℚ) :=
    (root_entry_weight (p:=79999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c13 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 8 5 =
      (14800000/14799981 : ℚ) :=
    (root_entry_weight (p:=799999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c14 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 8 7 =
      (40000000/39999997 : ℚ) :=
    (root_entry_weight (p:=19999999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c15 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 10 1 =
      (2048000/2047599 : ℚ) :=
    (root_entry_weight (p:=5119) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c16 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 11 2 =
      (32768000/32766877 : ℚ) :=
    (root_entry_weight (p:=51199) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c17 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 13 0 =
      (1630208/1629999 : ℚ) :=
    (root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c18 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 15 4 =
      (40960000/40959997 : ℚ) :=
    (root_entry_weight (p:=20479999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c19 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 17 2 =
      (2949120/2949119 : ℚ) :=
    (root_entry_weight (p:=3276799) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c20 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 18 1 =
      (7864320/7864313 : ℚ) :=
    (root_entry_weight (p:=1310719) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c21 : directedRootFilteredFactorAt 57600000 keepWithout131071 rowsWith4999Cap 24 1 =
      (41943040/41943039 : ℚ) := by decide +kernel
  simp (disch := decide) only [changedRoots, earlierProduct, Finset.prod_insert, Finset.prod_singleton,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21]

private def tighterProduct : ℚ :=
  (204800000/186745587 : ℚ) * (
    (200000000/199398999 : ℚ) * (
    (32000000000/31999995903 : ℚ) * (
    (800000000/799839987 : ℚ) * (
    (312500000/312499899 : ℚ) * (
    (8000000000/7999827999 : ℚ) * (
    (100000000/99999879 : ℚ) * (
    (40960000/38953899 : ℚ) * (
    (3906250000/3906249687 : ℚ) * (
    (51200000/51199743 : ℚ) * (
    (800000000/799999839 : ℚ) * (
    (40960000000/40959477759 : ℚ) * (
    (200000000/199999749 : ℚ) * (
    (320000000/319999983 : ℚ) * (
    (262144000/262092699 : ℚ) * (
    (163840000/163834389 : ℚ) * (
    (117964804096/117949944375 : ℚ) * (
    (204800000/204799989 : ℚ) * (
    (32768000/32767989 : ℚ) * (
    (2621440000/2621437749 : ℚ) * (
    (1 : ℚ)))))))))))))))))))))

set_option maxRecDepth 16000 in
private theorem tighter_selected :
    (∏ v∈changedRoots, directedRootFilteredFactorAt 57600000 (highRootFilter {83886079})
      rows v.1 v.2) = tighterProduct := by
  have c1 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 2 1 =
      (204800000/186745587 : ℚ) :=
    (root_entry_weight (p:=19) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c2 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 2 3 =
      (200000000/199398999 : ℚ) :=
    (root_entry_weight (p:=499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c3 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 2 9 =
      (32000000000/31999995903 : ℚ) :=
    (root_entry_weight (p:=7812499) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c4 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 3 4 =
      (800000000/799839987 : ℚ) :=
    (root_entry_weight (p:=4999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c5 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 3 8 =
      (312500000/312499899 : ℚ) :=
    (root_entry_weight (p:=3124999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c6 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 4 5 =
      (8000000000/7999827999 : ℚ) :=
    (root_entry_weight (p:=49999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c7 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 4 7 =
      (100000000/99999879 : ℚ) :=
    (root_entry_weight (p:=1249999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c8 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 5 0 =
      (40960000/38953899 : ℚ) :=
    (root_entry_weight (p:=31) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c9 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 5 8 =
      (3906250000/3906249687 : ℚ) :=
    (root_entry_weight (p:=12499999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c10 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 6 5 =
      (51200000/51199743 : ℚ) :=
    (root_entry_weight (p:=199999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c11 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 6 7 =
      (800000000/799999839 : ℚ) :=
    (root_entry_weight (p:=4999999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c12 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 7 4 =
      (40960000000/40959477759 : ℚ) :=
    (root_entry_weight (p:=79999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c13 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 8 5 =
      (200000000/199999749 : ℚ) :=
    (root_entry_weight (p:=799999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c14 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 8 7 =
      (320000000/319999983 : ℚ) :=
    (root_entry_weight (p:=19999999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c15 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 10 1 =
      (262144000/262092699 : ℚ) :=
    (root_entry_weight (p:=5119) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c16 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 11 2 =
      (163840000/163834389 : ℚ) :=
    (root_entry_weight (p:=51199) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c17 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 13 0 =
      (117964804096/117949944375 : ℚ) :=
    (root_entry_weight (p:=8191) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c18 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 15 4 =
      (204800000/204799989 : ℚ) :=
    (root_entry_weight (p:=20479999) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c19 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 17 2 =
      (32768000/32767989 : ℚ) :=
    (root_entry_weight (p:=3276799) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c20 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 18 1 =
      (2621440000/2621437749 : ℚ) :=
    (root_entry_weight (p:=1310719) (by decide) (by decide) (by decide) (by norm_num)
      (by decide +kernel)).trans (by decide +kernel)
  have c21 : directedRootFilteredFactorAt 57600000 (highRootFilter {83886079}) rows 24 1 =
      (1 : ℚ) := by decide +kernel
  simp (disch := decide) only [changedRoots, tighterProduct, Finset.prod_insert, Finset.prod_singleton,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21]

set_option maxRecDepth 24000 in
theorem root_bound {P : Finset ℕ} (noComposite : 83886079∉P) :
    OddFourHigh1459RootBound P rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) := by
  refine reweighted_root_bound_with_filter (excluded:={83886079}) (selected:=changedRoots)
    (fun q h => (Finset.mem_singleton.mp h).symm ▸ noComposite)
    contains_base checked weight_le (by decide +kernel) (by decide)
    earlier_selected tighter_selected (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos1052.ForcedCore.No524221Profile
