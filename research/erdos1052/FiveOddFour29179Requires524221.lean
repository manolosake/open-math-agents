import research.erdos1052.FiveOddFour29179No524221Profile
import research.erdos1052.FiveOddFour29179Requires389539

/-! The 29179 branch with neither 131071 nor 163819 requires 524221. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

open No524221Profile

private theorem ordinary_divides_part {p q : ℕ} (prime : q.Prime) (noTwo : q≠2) (noFive : q≠5)
    (divides : q∣p+1) : q∣ordinaryPart p := by
  let d := Nat.gcd (p+1) (2^26*5^12)
  have part : ordinaryPart p*d=p+1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have notDvd : ¬q∣d := by
    intro h
    rcases prime.dvd_mul.mp (h.trans (Nat.gcd_dvd_right _ _)) with h2 | h5
    · exact noTwo ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h2))
    · exact noFive ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_five).mp (prime.dvd_of_dvd_pow h5))
  exact (prime.dvd_mul.mp (part.symm ▸ divides)).resolve_right notDvd

set_option maxRecDepth 16000 in
private theorem supported_charge {p q : ℕ} (supported : p∈No524221Profile.candidates)
    (qp : q.Prime) (q2 : q≠2) (q5 : q≠5) (divides : q∣p+1) :
    abundance p*profileWeight rows p≤profileWeight rows q := by
  have divPart := ordinary_divides_part qp q2 q5 divides
  have verified : ordinaryPart p=1 ∨ (ordinaryPart p).Prime ∧
      abundance p*profileWeight rows p≤profileWeight rows (ordinaryPart p) := candidate_charges p supported
  rcases verified with one | ⟨partPrime, charge⟩
  · exact (qp.not_dvd_one (one ▸ divPart)).elim
  · have equal := (Nat.prime_dvd_prime_iff_eq qp partPrime).mp divPart
    subst q
    exact charge

private theorem certified_supplier_floor {a e p q : ℕ} {P : Finset ℕ}
    (prime : ∀ r∈P,r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r∈P,(r+1))=2^(a+1)*5^e*(∏ r∈P,r))
    (no2mod3 : ∀ r∈P,r%3≠2) (no313 : ∀ r∈P,¬313∣r+1)
    (classified : P.filter (fun r => r<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun r => r∈P))
    (short : 163819∈P ∨ 262111∈P) (hp : p∈P) (hq : q∈P) (divides : q∣p+1) :
    supplierFloor q≤p := by
  unfold supplierFloor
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
theorem five_odd_four_29179_has_524221_if_131071_163819_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (no163819 : 163819∉P) : 524221∈P := by
  by_contra no524221
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have classified := five_odd_four_29179_support_up_to_255847_if_131071_absent prime balance odd a3
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 source19477 absent
  have shortCases := five_odd_four_29179_8191_uses_one_of_two_short_suppliers
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have p262111 := (shortCases.resolve_left (fun h => no163819 h.1)).1
  have short : 163819∈P ∨ 262111∈P := Or.inr p262111
  have p389539 := five_odd_four_29179_has_389539_if_131071_163819_524221_absent prime balance
    odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
    source2539 source8191 source19477 absent no163819 no524221
  have fixedMem : fixed⊆P := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · have inFilter : q∈P.filter (fun p => p<255848) := by
        rw [classified]
        exact Finset.mem_union_left _ h
      exact (Finset.mem_filter.mp inFilter).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact p262111
      · exact p389539
  obtain ⟨close, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have no623263 : 623263∉P := by
    intro mem
    have equal := unique 19477 (by norm_num) (by decide) (by decide) 623263 mem 389539 p389539
      (by decide) (by decide)
    omega
  have noSup623263 {p : ℕ} (hp : p∈P) (div : 623263∣p+1) : False :=
    no623263 (close 623263 (by norm_num) (by decide) (by decide) p hp div)
  have p199399 : 199399∈P := fixedMem (by decide +kernel)
  have cases4999 {p : ℕ} (hp : p∈P) (div : 4999∣p+1) :=
    five_odd_four_29179_4999_supplier_cases_with_199399 prime balance no2mod3 no313 required p199399 hp div
  have no49980001 : 49980001∉P := by
    intro mem
    have possibilities := cases4999 mem (by decide)
    omega
  have notRejected (p : ℕ) (mem : p∈rejected) : p∉P := by
    simp only [rejected, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no524221
    · exact no623263
    · exact fun hp => noSup623263 hp (by decide)
    · exact fun hp => noSup623263 hp (by decide)
    · exact fun hp => noSup623263 hp (by decide)
    · exact fun hp => noSup623263 hp (by decide)
    · exact no49980001
  have supported {p : ℕ} (hp : p∈P) (cap : p≤57600000) : p∈No524221Profile.candidates := by
    rw [candidates_eq]
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => notRejected p h hp⟩
    by_cases small : p<255848
    · have low := classified ▸ Finset.mem_filter.mpr ⟨hp, small⟩
      rcases Finset.mem_union.mp low with h | h
      · exact Finset.mem_union_left _ h
      · have equal := Finset.mem_singleton.mp (Finset.mem_filter.mp h).1
        exact (no163819 (equal ▸ hp)).elim
    · have high := five_odd_four_29179_support_to_profile_cutoff prime balance no2mod3 no313
        classified short hp (by omega) cap
      simpa [no163819] using Finset.mem_union_right oddFour29179LowSupportWithout131071 high
  have restricted : directedProfileOK special (oddFourHigh1459Edge 131071) rows = true :=
    directed_profile_of_restricting_edges checked (fun _ _ h => high1459_edge_to_11 h)
  have charge63987199 {p : ℕ} (hp : p∈P) (hq : 63987199∈P) (div : 63987199∣p+1) :
      abundance p*profileWeight rows p≤profileWeight rows 63987199 := by
    have lower : 3199359949≤p :=
      certified_supplier_floor prime balance no2mod3 no313 classified short hp hq div
    exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  have charge {p q : ℕ} (hp : p∈P) (hq : q∈P) (qSmall : q≤57600000) (div : q∣p+1) :
      abundance p*profileWeight rows p≤profileWeight rows q := by
    have q5 : q≠5 := by
      rintro rfl
      exact no2mod3 5 hq (by decide)
    by_cases small : p≤57600000
    · exact supported_charge (supported hp small) (prime q hq).1 (prime q hq).2 q5 div
    rcases tail_caps q (supported hq qSmall) with rfl | rfl | rfl | ⟨r, hr, dr⟩ | cap
    · exact (no2mod3 p hp (by omega)).elim
    · exact (no313 p hp div).elim
    · rcases cases4999 hp div with rfl | lower
      · decide +kernel
      · exact directed_profile_charge_at restricted (by decide) lower (by decide +kernel)
    · have equal := unique q (prime q hq).1 (prime q hq).2 (by simpa using q5)
        p hp r (fixedMem hr) div dr
      have ceiling := fixed_in_cutoff r hr
      exact (small (equal.symm ▸ ceiling)).elim
    · have size := child_size (prime p hp).1 (prime p hp).2 (prime q hq).1 (prime q hq).2
        (by simpa only [Nat.add_comm 1 p] using div)
      have floorBound := certified_supplier_floor prime balance no2mod3 no313 classified short hp hq div
      have further : (if q=389539 then 77907799 else 0)≤p := by
        split
        · rename_i eq
          subst q
          have p9739 : 9739∈P := fixedMem (by decide +kernel)
          obtain ⟨r, hr, dr, choices⟩ := five_odd_four_389539_refined_supplier_cases
            prime balance a3 fourDvd no2mod3 core p9739 hq
          have equal := unique 389539 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr
          omega
        · exact Nat.zero_le _
      have lower : tailFloor q≤p := by
        exact max_le (by omega) (max_le (by omega) (max_le floorBound further))
      exact directed_profile_charge_at restricted (by unfold tailFloor; omega) lower cap
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (sq : q∈special)
      (_ : q∉oddFourHigh1459Special) (div : q∣1+p) :
      abundance p*profileWeight rows p≤profileWeight rows q := by
    have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases eq : q=63987199
    · subst q
      exact charge63987199 hp hq dp
    · exact charge hp hq (special_in_cutoff q sq eq) dp
  have noComposite : 83886079∉P := by
    intro mem
    have impossible := (Nat.dvd_prime (prime _ mem).1).mp (by decide : 181∣83886079)
    omega
  have aLower := five_odd_four_core_binary_exponent_at_least_37 (by omega : 0<a) prime balance core
  exact five_odd_four_high1459_excludes_with_root_bound_sized (by decide) restricted slot_caps
    (by decide) (by decide) le_rfl aLower (root_bound noComposite) prime balance odd no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 (by norm_num) (by decide) (by decide) absent
    (fun _ hp div _ => charge hp (fixedMem (by decide +kernel)) (by decide) div)
    (fun _ hp div _ => charge hp p1459 (by decide) div) chargeExtra

end Erdos1052.ForcedCore
