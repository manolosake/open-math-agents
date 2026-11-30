import research.erdos1052.FiveOddFour29179LargeShiftChain
import research.erdos1052.FiveOddFour29179ExteriorSupplierFloors

/-! Verify a 29179 support profile against the ordinary supplier bounds. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour29179ProfileTailFloor (q : ℕ) : ℕ :=
  max (max 57600001 (max (2*q-1) (max (No524221Profile.supplierFloor q) (if q=163819 then 524220799 else 0))))
    (max (max (if q=524221 then 419376799 else 0) (if q=389539 then 77907799 else 0))
      (oddFour29179ExteriorSupplierFloor q))

structure OddFour29179SupplierProfileOK (candidates fixed special : Finset ℕ) (rows : List ParentWeight)
    (refined : Finset ℕ := ∅) : Prop where
  checked : directedProfileOK special (oddFourHigh1459Edge 131071) rows = true
  slotCaps : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1
  distinguishedFixed : ({1249, 9739} : Finset ℕ) ⊆ fixed
  fixedInCutoff : ∀ q∈fixed, q≤57600000
  specialInCutoff : ∀ q∈special, q≠63987199 → q∉refined → q≤57600000
  innerCharge : ∀ p∈candidates, ∀ q∈candidates, q∣p+1 → abundance p*profileWeight rows p≤profileWeight rows q
  tailCaps : ∀ q∈candidates, q=3 ∨ q=313 ∨ q=4999 ∨ (∃ r∈fixed, q∣r+1) ∨ q∈refined ∨
    terminalFactor (oddFour29179ProfileTailFloor q)≤profileWeight rows q
  cap63987199 : terminalFactor 3199359949≤profileWeight rows 63987199
  link63987199 : abundance 63987199*profileWeight rows 63987199≤profileWeight rows 4999
  tailCap4999 : terminalFactor 154899013≤profileWeight rows 4999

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
theorem five_odd_four_29179_excludes_with_supplier_profile {a e iMax jCount : ℕ}
    {P candidates fixed special refined : Finset ℕ}
    {rows : List ParentWeight}
    (profile : OddFour29179SupplierProfileOK candidates fixed special rows refined)
    (iMin : (2 : ℕ) ≤ iMax)
    (rootBound : OddFourHigh1459RootBound P rows 131071 57600000 iMax jCount 37 (directedRootTailFactor iMax jCount))
    (supported : ∀ {p}, p∈P → p≤57600000 → p∈candidates)
    (fixedMem : fixed⊆P)
    (refinedCharge : ∀ {p q}, p∈P → q∈P → q∈refined → 57600000<p → q∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows q)
    (cases4999 : ∀ {p}, p∈P → 4999∣p+1 → p=63987199 ∨ 154899013≤p)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (absent : 131071∉P)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (jMin : 1≤jCount := by decide) : False := by
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  have charge63987199 {p : ℕ} (hp : p∈P) (hq : 63987199∈P) (div : 63987199∣p+1) :
      abundance p*profileWeight rows p≤profileWeight rows 63987199 := by
    have lower : 3199359949≤p :=
      short8191_supplier_floor prime balance no2mod3 no313 classified short hp hq div
    exact directed_profile_charge_at profile.checked (by decide) lower profile.cap63987199
  have charge {p q : ℕ} (hp : p∈P) (hq : q∈P) (qSmall : q≤57600000) (div : q∣p+1) :
      abundance p*profileWeight rows p≤profileWeight rows q := by
    by_cases small : p≤57600000
    · exact profile.innerCharge _ (supported hp small) _ (supported hq qSmall) div
    rcases profile.tailCaps q (supported hq qSmall) with rfl | rfl | rfl | ⟨r, hr, dr⟩ | refineQ | cap
    · exact (no2mod3 p hp (by omega)).elim
    · exact (no313 p hp div).elim
    · rcases cases4999 hp div with rfl | lower
      · exact profile.link63987199
      · exact directed_profile_charge_at profile.checked (by decide) lower profile.tailCap4999
    · have q5 : q∉({5} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        rintro rfl
        exact no2mod3 5 hq (by decide)
      have same := unique q (prime q hq).1 (prime q hq).2 q5 p hp r (fixedMem hr) div dr
      exact (small (same.symm ▸ profile.fixedInCutoff r hr)).elim
    · exact refinedCharge hp hq refineQ (by omega) div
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
          have p9739 : 9739∈P := fixedMem (profile.distinguishedFixed (by decide))
          obtain ⟨r, hr, dr, options⟩ :=
            five_odd_four_389539_refined_supplier_cases prime balance a3 fourDvd no2mod3 core p9739 hq
          have same := unique 389539 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr
          omega
        · exact Nat.zero_le _
      have exteriorFloor := five_odd_four_29179_exterior_supplier_floor prime balance no2mod3 no313
        classified short hp hq div (by omega)
      have lower : oddFour29179ProfileTailFloor q≤p :=
        max_le (max_le (by omega) (max_le (by omega) (max_le checkedFloor extra)))
          (max_le (max_le floor524221 floor389539) exteriorFloor)
      exact directed_profile_charge_at profile.checked (by unfold oddFour29179ProfileTailFloor; omega) lower cap
  have chargeExtra (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (sq : q∈special)
      (_ : q∉oddFourHigh1459Special) (div : q∣1+p) :
      abundance p*profileWeight rows p≤profileWeight rows q := by
    have divides : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases equal : q=63987199
    · subst q
      exact charge63987199 hp hq divides
    · by_cases qSmall : q≤57600000
      · exact charge hp hq qSmall divides
      · have refineQ : q∈refined := by
          by_contra notRefined
          exact qSmall (profile.specialInCutoff q sq equal notRefined)
        have size := child_size (prime p hp).1 (prime p hp).2 (prime q hq).1 (prime q hq).2 div
        exact refinedCharge hp hq refineQ (by omega) divides
  have aLower := five_odd_four_core_binary_exponent_at_least_37 (by omega : 0<a) prime balance core
  exact five_odd_four_high1459_excludes_with_root_bound_sized (by decide) profile.checked profile.slotCaps
    iMin jMin le_rfl aLower rootBound
    prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    (by norm_num) (by decide) (by decide) absent
    (fun _ hp d _ => charge hp (fixedMem (profile.distinguishedFixed (by decide))) (by decide) d)
    (fun _ hp d _ => charge hp p1459 (by decide) d) chargeExtra

end Erdos1052.ForcedCore
