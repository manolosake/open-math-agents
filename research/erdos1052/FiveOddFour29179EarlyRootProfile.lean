import research.erdos1052.FiveOddFour29179Requires524221
import research.erdos1052.FiveOddFour29179CompositeRootFilter

/-! In the early 29179 branch, omitting 799999 forces two other large roots. -/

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

private def excludedRoots : Finset ℕ := {799999, 1310719}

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
theorem root_bound {P : Finset ℕ} (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (no799999 : 799999∉P) (no1310719 : 1310719∉P) :
    OddFourHigh1459RootBound P rows 131071 57600000 26 13 37 (directedRootTailFactor 26 13) := by
  let removed := excludedRoots ∪ CompositeRootsAt29179.excluded
  let selected := reweighted ∪ CompositeRootsAt29179.indices
  let earlier : ℚ := ∏ v∈reweighted, abundance (root v)*profileWeight rowsWith4999Cap (root v)
  let refined : ℚ := ∏ v∈reweighted,
    if root v∈excludedRoots then 1 else abundance (root v)*profileWeight rows (root v)
  have absent : ∀ p∈removed, p∉P := by
    intro p mem
    rcases Finset.mem_union.mp mem with missing | composite
    · rcases Finset.mem_insert.mp missing with rfl | rest
      · exact no799999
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
      rows v.1 v.2) = refined := by
    rw [Finset.prod_union independent, CompositeRootsAt29179.filtered_product, mul_one]
    apply Finset.prod_congr rfl
    intro v mem
    obtain ⟨parity, small, retained, notComposite⟩ := reweighted_geometry v mem
    by_cases dropped : root v∈excludedRoots
    · have removedNow : root v∈removed := Finset.mem_union_left _ dropped
      change (if highRootFilter removed (root v) then directedRootFactorAt 57600000 rows v.1 v.2 else 1) =
        if root v∈excludedRoots then 1 else abundance (root v)*profileWeight rows (root v)
      simp [highRootFilter, removedNow, dropped]
    · have retainedNow : highRootFilter removed (root v) = true := by
        simp [highRootFilter, retained, removed, dropped, notComposite]
      simpa only [if_neg dropped] using
        (root_entry_weight (rows:=rows) (p:=root v) rfl parity small (reweighted_prime mem) retainedNow)
  exact reweighted_root_bound_with_filter absent contains_base checked weight_le (by decide +kernel)
    subset oldSelected newSelected
    (mul_pos (by decide +kernel) CompositeRootsAt29179.unfiltered_product_pos)
    (by decide +kernel) (by decide +kernel)

end Early29179Profile

open Early29179Profile

private theorem early_short8191_supplier_floor {a e p q : ℕ} {P : Finset ℕ}
    (prime : ∀ r∈P,r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r∈P,(r+1))=2^(a+1)*5^e*(∏ r∈P,r))
    (no2mod3 : ∀ r∈P,r%3≠2) (no313 : ∀ r∈P,¬313∣r+1)
    (classified : P.filter (fun r => r<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun r => r∈P))
    (early : 163819∈P) (hp : p∈P) (hq : q∈P) (divides : q∣p+1) :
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
      classified (Or.inl early) hp hq divides (List.mem_of_find?_eq_some found)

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
  by_contra missing1310719
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have classified := five_odd_four_29179_support_up_to_255847_if_131071_absent prime balance odd a3
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 source19477 absent
  have fixedMem : fixed⊆P := by
    intro q hq
    rcases Finset.mem_union.mp hq with low | added
    · exact (Finset.mem_filter.mp (classified.symm ▸ Finset.mem_union_left _ low)).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at added
      rcases added with rfl | rfl
      · exact early
      · exact p1249999
  obtain ⟨close, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have cases4999 {p : ℕ} (hp : p∈P) (div : 4999∣p+1) :=
    five_odd_four_29179_4999_supplier_cases_with_199399 prime balance no2mod3 no313 required
      (fixedMem (by decide +kernel) : 199399∈P) hp div
  have blocked1310719 {p : ℕ} (hp : p∈P) (div : 1310719∣p+1) : False :=
    missing1310719 (close 1310719 (by norm_num) (by decide) (by decide) p hp div)
  have notRejected (p : ℕ) (mem : p∈rejected) : p∉P := by
    simp only [rejected, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact p799999
    · exact missing1310719
    · intro hp
      have possibilities := cases4999 hp (by decide)
      omega
    · exact fun hp => blocked1310719 hp (by decide)
    · exact fun hp => blocked1310719 hp (by decide)
  have supported {p : ℕ} (hp : p∈P) (small : p≤57600000) : p∈Early29179Profile.candidates := by
    rw [candidates_eq]
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => notRejected p h hp⟩
    by_cases low : p<255848
    · have old := classified ▸ Finset.mem_filter.mpr ⟨hp, low⟩
      rcases Finset.mem_union.mp old with left | right
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ left)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp right).1)
    · have high := five_odd_four_29179_support_to_profile_cutoff prime balance no2mod3 no313
        classified (Or.inl early) hp (by omega) small
      exact Finset.mem_union_right _ (by simpa only [decide_eq_true early] using high)
  have restricted : directedProfileOK special (oddFourHigh1459Edge 131071) rows = true :=
    directed_profile_of_restricting_edges checked (fun _ _ h => high1459_edge_to_11 h)
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  have charge63987199 {p : ℕ} (hp : p∈P) (hq : 63987199∈P) (div : 63987199∣p+1) :
      abundance p*profileWeight rows p≤profileWeight rows 63987199 := by
    have lower : 3199359949≤p :=
      early_short8191_supplier_floor prime balance no2mod3 no313 classified early hp hq div
    exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
  have charge {p q : ℕ} (hp : p∈P) (hq : q∈P) (qSmall : q≤57600000) (div : q∣p+1) :
      abundance p*profileWeight rows p≤profileWeight rows q := by
    by_cases small : p≤57600000
    · exact inner_charge (supported hp small) (supported hq qSmall) div
    rcases tail_caps q (supported hq qSmall) with rfl | rfl | rfl | ⟨r, hr, dr⟩ | cap
    · exact (no2mod3 p hp (by omega)).elim
    · exact (no313 p hp div).elim
    · rcases cases4999 hp div with rfl | lower
      · decide +kernel
      · exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
    · have q5 : q∉({5} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        rintro rfl
        exact no2mod3 5 hq (by decide)
      have same := unique q (prime q hq).1 (prime q hq).2 q5 p hp r (fixedMem hr) div dr
      exact (small (same.symm ▸ fixed_in_cutoff r hr)).elim
    · have size := child_size (prime p hp).1 (prime p hp).2 (prime q hq).1 (prime q hq).2
        (by simpa only [Nat.add_comm 1 p] using div)
      have checkedFloor := early_short8191_supplier_floor prime balance no2mod3 no313
        classified early hp hq div
      have extra : (if q=163819 then 524220799 else 0)≤p := by
        split
        · rename_i equal
          subst q
          obtain ⟨r, hr, dr, options⟩ :=
            five_odd_four_29179_163819_large_supplier_cases prime balance a3 no2mod3 no313 fourDvd classified early
          have same := unique 163819 (prime _ early).1 (by decide) (by decide) p hp r hr div dr
          omega
        · exact Nat.zero_le _
      have lower : tailFloor q≤p := max_le (by omega) (max_le (by omega) (max_le checkedFloor extra))
      exact directed_profile_charge_at restricted (by unfold tailFloor; omega) lower cap
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (sq : q∈special)
      (_ : q∉oddFourHigh1459Special) (div : q∣1+p) :
      abundance p*profileWeight rows p≤profileWeight rows q := by
    have divides : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases equal : q=63987199
    · subst q
      exact charge63987199 hp hq divides
    · exact charge hp hq (special_in_cutoff q sq equal) divides
  have aLower := five_odd_four_core_binary_exponent_at_least_37 (by omega : 0<a) prime balance core
  exact five_odd_four_high1459_excludes_with_root_bound_sized (by decide) restricted slot_caps
    (by decide) (by decide) le_rfl aLower (root_bound prime p799999 missing1310719)
    prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    (by norm_num) (by decide) (by decide) absent
    (fun _ hp d _ => charge hp (fixedMem (by decide +kernel)) (by decide) d)
    (fun _ hp d _ => charge hp p1459 (by decide) d) chargeExtra

end Erdos1052.ForcedCore
