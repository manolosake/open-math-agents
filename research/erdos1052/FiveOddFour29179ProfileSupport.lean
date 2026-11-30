import research.erdos1052.FiveOddFour29179ExtendedSupport

/-! Combine the profile-support intervals and bound simultaneous membership. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour29179CandidatesToProfileCutoff (has163819 : Bool) : Finset ℕ :=
  (oddFour29179IntermediateCandidates has163819).erase 1048447 ∪ oddFour29179ExtendedCandidates has163819

private theorem short8191_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (short8191 : 163819∈P ∨ 262111∈P) (p : ℕ) (hp : p∈P) (divides : 8191∣p+1) :
    p=163819 ∨ p=262111 := by
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have p8191 : Nat.Prime 8191 := by norm_num
  rcases short8191 with h | h
  · exact Or.inl (unique 8191 p8191 (by decide) (by decide) p hp 163819 h divides (by decide))
  · exact Or.inr (unique 8191 p8191 (by decide) (by decide) p hp 262111 h divides (by decide))

theorem five_odd_four_29179_support_to_profile_cutoff {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short8191 : 163819∈P ∨ 262111∈P)
    (mem : r∈P) (large : 255848≤r) (small : r≤57600000) :
    r∈oddFour29179CandidatesToProfileCutoff (decide (163819∈P)) := by
  by_cases intermediate : r≤1310719
  · have no1048447 : r≠1048447 := by
      rintro rfl
      rcases short8191_supplier_cases prime balance short8191 1048447 mem (by decide) with same | same <;> omega
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨no1048447,
      five_odd_four_29179_intermediate_support prime balance no2mod3 no313 classified mem large intermediate⟩)
  · exact Finset.mem_union_right _ (five_odd_four_29179_extended_support prime balance no2mod3 no313
      classified short8191 mem (by omega) small)

private def ordinaryShiftPart (p : ℕ) : ℕ := (p+1) / Nat.gcd (p+1) (2^26*5^12)

private def supportKey (p : ℕ) : Sum ℕ ℕ :=
  if ordinaryShiftPart p=1 then Sum.inl p else Sum.inr (ordinaryShiftPart p)

set_option maxRecDepth 16000 in
private theorem ordinary_parts_of_profile_candidates (has : Bool) :
    ∀ p∈oddFour29179CandidatesToProfileCutoff has,
      ordinaryShiftPart p≠1 → ¬2∣ordinaryShiftPart p ∧ ¬5∣ordinaryShiftPart p ∧ ordinaryShiftPart p∣p+1 := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_support_to_profile_cutoff_card {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short8191 : 163819∈P ∨ 262111∈P) :
    (P.filter (fun p => 255848≤p ∧ p≤57600000)).card ≤ if 163819∈P then 48 else 50 := by
  let window := P.filter (fun p => 255848≤p ∧ p≤57600000)
  let has163819 := decide (163819∈P)
  have bounded : window ⊆ oddFour29179CandidatesToProfileCutoff has163819 := by
    intro p hp
    obtain ⟨mem, low, high⟩ := Finset.mem_filter.mp hp
    exact five_odd_four_29179_support_to_profile_cutoff prime balance no2mod3 no313 classified short8191 mem low high
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have injective : Set.InjOn supportKey ↑window := by
    intro p hp q hq equal
    by_cases pOne : ordinaryShiftPart p=1
    · by_cases qOne : ordinaryShiftPart q=1
      · simpa [supportKey, pOne, qOne] using equal
      · simp [supportKey, pOne, qOne] at equal
    · have qOne : ordinaryShiftPart q≠1 := by
        intro qIsOne
        simp [supportKey, pOne, qIsOne] at equal
      have same : ordinaryShiftPart p=ordinaryShiftPart q := by
        simpa [supportKey, pOne, qOne] using equal
      obtain ⟨d, dp, divides⟩ := Nat.exists_prime_and_dvd pOne
      obtain ⟨noTwo, noFive, pDvd⟩ := ordinary_parts_of_profile_candidates has163819 p (bounded hp) pOne
      have qDvd := (ordinary_parts_of_profile_candidates has163819 q (bounded hq) qOne).2.2
      rw [←same] at qDvd
      have d2 : d≠2 := fun h => noTwo (h ▸ divides)
      have d5 : d∉({5} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        rintro rfl
        exact noFive divides
      exact unique d dp d2 d5 p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        q (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1 (divides.trans pDvd) (divides.trans qDvd)
  have count : ∀ has, ((oddFour29179CandidatesToProfileCutoff has).image supportKey).card =
      (if has then 48 else 50) := by
    intro has
    cases has <;> decide +kernel
  calc
    window.card = (window.image supportKey).card := (Finset.card_image_of_injOn injective).symm
    _ ≤ ((oddFour29179CandidatesToProfileCutoff has163819).image supportKey).card :=
      Finset.card_le_card (Finset.image_subset_image bounded)
    _ = _ := by rw [count]; by_cases h : 163819∈P <;> simp [has163819, h]

end Erdos1052.ForcedCore
