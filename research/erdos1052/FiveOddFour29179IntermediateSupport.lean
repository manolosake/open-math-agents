import research.erdos1052.FiveOddFour29179LargeCofactors

/-! Possible support between the classified low window and 1310719. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private def commonIntermediateCandidates : Finset ℕ :=
  {329191, 389539, 409579, 524287, 623263, 635149, 639949, 655351,
   799999, 819157, 999979, 1023949, 1048573, 1249939, 1249999, 1310719}

def oddFour29179IntermediateCandidates (has163819 : Bool) : Finset ℕ :=
  commonIntermediateCandidates ∪ (if has163819 then ∅ else {262111, 524221, 1048447})

theorem prime_in_candidate_table {p : ℕ} {candidates witnesses : Finset ℕ}
    (prime : p.Prime)
    (entry : p∈candidates ∨ ∃ d∈witnesses, 1<d ∧ d<p ∧ d∣p) : p∈candidates := by
  rcases entry with candidate | ⟨d, _, lower, upper, divides⟩
  · exact candidate
  · have impossible := (Nat.dvd_prime prime).mp divides
    omega

set_option maxRecDepth 16000 in
private theorem smooth_intermediate_candidate {p : ℕ} (prime : p.Prime) (res : p%6=1)
    (large : 255848≤p) (small : p≤1310719)
    (smooth : ∀ d : ℕ, d.Prime → d≠2 → d∣p+1 → d=5) : p∈commonIntermediateCandidates := by
  obtain ⟨i, j, formula⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : p+1≠0) smooth
  have iPower : 2^i≤p+1 := Nat.le_of_dvd (by omega) ⟨5^j, formula⟩
  have jPower : 5^j≤p+1 := Nat.le_of_dvd (by omega) ⟨2^i, formula.trans (Nat.mul_comm ..)⟩
  have iBound : i<21 := by
    by_contra! h
    have lower := (Nat.pow_le_pow_right (by decide : 0<2) h).trans iPower
    norm_num at lower
    omega
  have jBound : j<9 := by
    by_contra! h
    have lower := (Nat.pow_le_pow_right (by decide : 0<5) h).trans jPower
    norm_num at lower
    omega
  have table : ∀ i : Fin 21, ∀ j : Fin 9,
      let x := 2^i.val*5^j.val-1
      255848≤x → x≤1310719 → x%6=1 → x∈commonIntermediateCandidates ∨
        ∃ d∈({7, 11, 23, 31, 79, 191} : Finset ℕ), 1<d ∧ d<x ∧ d∣x := by decide +kernel
  have entry := table ⟨i, iBound⟩ ⟨j, jBound⟩
  dsimp only at entry
  rw [←formula, Nat.add_sub_cancel] at entry
  exact prime_in_candidate_table prime (entry large small res)

private def shortCofactors : Finset ℕ := {2, 8, 20, 32, 50, 80, 128, 200}

set_option maxRecDepth 16000 in
theorem oddFour29179_available_shift_factor_floor (has : Bool) :
    ∀ q∈oddFour29179AvailableLargeCofactorPrimes has, 4999≤q := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem large_cofactor_below_263 (has : Bool) :
    ∀ k∈oddFour29179LargeCofactors has, k<263 → k∈shortCofactors := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem low_shift_candidate_table (has : Bool) :
    ∀ q∈oddFour29179AvailableLargeCofactorPrimes has, ∀ k∈shortCofactors,
      let x := q*k-1
      255848≤x → x≤1310719 → x∈oddFour29179IntermediateCandidates has ∨
        ∃ d∈({5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 47, 53, 61, 67, 113, 241, 277} : Finset ℕ),
          1<d ∧ d<x ∧ d∣x := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem high_shift_candidate_table (has : Bool) :
    ∀ q∈oddFour29179IntermediateCandidates has,
      let x := 2*q-1
      x≤1310719 → x∈oddFour29179IntermediateCandidates has ∨
        ∃ d∈({5, 7, 13, 17, 19, 59} : Finset ℕ), 1<d ∧ d<x ∧ d∣x := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_intermediate_support {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (mem : r∈P) (large : 255848≤r) (small : r≤1310719) :
    r∈oddFour29179IntermediateCandidates (decide (163819∈P)) := by
  let has163819 := decide (163819∈P)
  obtain ⟨close, _, _, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  induction r using Nat.strong_induction_on with
  | h r earlier =>
    obtain ⟨rp, r2⟩ := prime r mem
    by_contra missing
    apply missing (Finset.mem_union_left _ (smooth_intermediate_candidate rp
      (prime_mod_six_of_no2mod3 rp (by omega) (no2mod3 r mem)) large small ?_))
    intro q qp q2 divides
    by_contra q5
    have ordinary : q∉({5}:Finset ℕ) := by simpa using q5
    have qMem := close q qp q2 ordinary r mem divides
    have q3 : q≠3 := by
      rintro rfl
      exact no2mod3 r mem (by omega)
    have qLarge : 3<q := by have := qp.two_le; omega
    have qRem := prime_mod_six_of_no2mod3 qp qLarge (no2mod3 q qMem)
    obtain ⟨k, shift⟩ := divides
    have rem := cofactor_mod_six rp (by omega) (no2mod3 r mem) qRem shift
    have exactShift : q*k-1=r := by rw [←shift, Nat.add_sub_cancel]
    by_cases qSmall : q<255848
    · have available := five_odd_four_29179_available_low_shift_factor prime balance no2mod3 no313
        classified mem large qSmall qp q2 q5 ⟨k,shift⟩
      have qFloor := oddFour29179_available_shift_factor_floor has163819 q available
      have short : k<263 := by
        by_contra! h
        have tooBig : 4999*263≤q*k := Nat.mul_le_mul qFloor h
        omega
      have tableEntry := five_odd_four_29179_large_cofactors prime balance no2mod3 no313
        classified mem qp (by omega) shift rem (by omega)
      have kShort := large_cofactor_below_263 has163819 k tableEntry short
      have candidate := low_shift_candidate_table has163819 q available k kShort
      dsimp only at candidate
      rw [exactShift] at candidate
      exact missing (prime_in_candidate_table rp (candidate large small))
    · have short : k<8 := by
        by_contra! h
        have tooBig : 255848*8≤q*k := Nat.mul_le_mul (by omega) h
        omega
      have two : k=2 := by omega
      subst k
      rw [Nat.mul_comm] at exactShift
      have qKnown := earlier q (by omega) qMem (by omega) (by omega)
      have candidate := high_shift_candidate_table has163819 q qKnown
      dsimp only at candidate
      rw [exactShift] at candidate
      exact missing (prime_in_candidate_table rp (candidate small))

set_option maxRecDepth 16000 in
theorem oddFour29179IntermediateCandidates_card :
    (oddFour29179IntermediateCandidates false).card = 19 ∧
      (oddFour29179IntermediateCandidates true).card = 16 := by decide +kernel

-- Two candidates with the same value here would both supply one ordinary prime.
private def intermediateSupplierRepresentative (p : ℕ) : ℕ :=
  if p=623263 then 389539 else if p=1023949 then 409579 else if p=1048447 then 262111 else p

private theorem intermediate_representative_collisions {p q : ℕ}
    (equal : intermediateSupplierRepresentative p = intermediateSupplierRepresentative q) :
    p=q ∨ ∃ d∈({8191, 19477, 20479} : Finset ℕ), d∣p+1 ∧ d∣q+1 := by
  unfold intermediateSupplierRepresentative at equal
  split_ifs at equal <;> first
    | exact Or.inl (by omega)
    | exact Or.inr ⟨8191, by decide, by omega, by omega⟩
    | exact Or.inr ⟨19477, by decide, by omega, by omega⟩
    | exact Or.inr ⟨20479, by decide, by omega, by omega⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_intermediate_support_card {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P)) :
    (P.filter (fun p => 255848≤p ∧ p≤1310719)).card ≤ if 163819∈P then 14 else 16 := by
  let window := P.filter (fun p => 255848≤p ∧ p≤1310719)
  let has163819 := decide (163819∈P)
  have bounded : window ⊆ oddFour29179IntermediateCandidates has163819 := by
    intro p hp
    obtain ⟨mem, lower, upper⟩ := Finset.mem_filter.mp hp
    exact five_odd_four_29179_intermediate_support prime balance no2mod3 no313 classified mem lower upper
  have ordinary : ∀ d∈({8191, 19477, 20479} : Finset ℕ), d.Prime ∧ d≠2 ∧ d∉({5} : Finset ℕ) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> exact ⟨by norm_num, by decide, by decide⟩
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have injective : Set.InjOn intermediateSupplierRepresentative ↑window := by
    intro p hp q hq equal
    rcases intermediate_representative_collisions equal with same | ⟨d, hd, pDvd, qDvd⟩
    · exact same
    · obtain ⟨dp, d2, d5⟩ := ordinary d hd
      exact unique d dp d2 d5 p (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        q (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).1 pDvd qDvd
  have count : ∀ has, ((oddFour29179IntermediateCandidates has).image
      intermediateSupplierRepresentative).card = (if has then 14 else 16) := by
    intro has
    cases has <;> decide +kernel
  calc
    window.card = (window.image intermediateSupplierRepresentative).card :=
      (Finset.card_image_of_injOn injective).symm
    _ ≤ ((oddFour29179IntermediateCandidates has163819).image intermediateSupplierRepresentative).card :=
      Finset.card_le_card (Finset.image_subset_image bounded)
    _ = _ := by rw [count]; by_cases h : 163819∈P <;> simp [has163819, h]

end Erdos1052.ForcedCore
