import research.erdos1052.FiveOddFour29179IntermediateSupport

/-! Possible support up to the weighted profile cutoff, using the short supplier of 8191. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private def commonExtendedCandidates : Finset ℕ :=
  {1316767, 1999957, 2497849, 2499949, 2499997, 2620927, 3124999, 3276799, 3291919, 3999949,
   4095199, 4095799, 4986103, 4999759, 4999999, 5081191, 5242807, 7812499, 8190397, 9999511,
   9999991, 10485613, 10485751, 12465259, 12499999, 12702979, 12798979, 13107019, 14939647,
   15878749, 16380799, 16382719, 16383139, 16383439, 16459549, 16777183, 19999981, 19999999,
   20478949, 20479999, 25577983, 25594999, 26213023, 26213119, 26214379, 26335279, 31163149,
   31757449, 31757497, 32766367, 32767549, 39998071, 39999499, 40623679, 40649599, 40911679,
   40957897, 40957999, 42136447, 49860991, 49861039, 49980001, 51195919, 51197449, 52670557}

def oddFour29179ExtendedCandidates (has163819 : Bool) : Finset ℕ :=
  commonExtendedCandidates ∪ (if has163819 then ∅ else {13105549, 20968879})

private def extendedSmallFactorCofactors : Finset ℕ :=
  {2, 8, 20, 32, 50, 80, 128, 200, 320, 500, 512, 800, 1250, 1280, 2000, 2048, 3200, 5000,
   5120, 8000, 8192, 9998, 10238}

private def extendedLargeFactorCofactors : Finset ℕ := {2, 8, 20, 32, 50, 80, 128, 200}

set_option maxRecDepth 16000 in
private theorem extended_small_factor_cofactors (has : Bool) :
    ∀ k∈oddFour29179LargeCofactors has, k<11523 → k∈extendedSmallFactorCofactors := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem extended_large_factor_cofactors (has : Bool) :
    ∀ k∈oddFour29179LargeCofactors has, k<226 → k∈extendedLargeFactorCofactors := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem smooth_extended_candidate {p : ℕ} (prime : p.Prime) (res : p%6=1)
    (large : 1310719<p) (small : p≤57600000)
    (smooth : ∀ d : ℕ, d.Prime → d≠2 → d∣p+1 → d=5) : p∈commonExtendedCandidates := by
  obtain ⟨i, j, formula⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : p+1≠0) smooth
  have iBound : i<26 := by
    by_contra! outside
    have le : 2^i≤p+1 := Nat.le_of_dvd (by omega) ⟨5^j, formula⟩
    have lower := (Nat.pow_le_pow_right (by decide : 0<2) outside).trans le
    norm_num at lower
    omega
  have jBound : j<12 := by
    by_contra! outside
    have le : 5^j≤p+1 := Nat.le_of_dvd (by omega) ⟨2^i, formula.trans (Nat.mul_comm ..)⟩
    have lower := (Nat.pow_le_pow_right (by decide : 0<5) outside).trans le
    norm_num at lower
    omega
  have table : ∀ i : Fin 26, ∀ j : Fin 12,
      let x := 2^i.val*5^j.val-1
      1310719<x → x≤57600000 → x%6=1 → x∈commonExtendedCandidates ∨
        ∃ d∈({7, 11, 17, 19, 31, 47, 263, 719, 839, 1471, 1879, 2411, 3251} : Finset ℕ),
          1<d ∧ d<x ∧ d∣x := by decide +kernel
  have entry := table ⟨i, iBound⟩ ⟨j, jBound⟩
  dsimp only at entry
  rw [←formula, Nat.add_sub_cancel] at entry
  exact prime_in_candidate_table prime (entry large small res)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem extended_small_factor_table (has : Bool) :
    ∀ q∈oddFour29179AvailableLargeCofactorPrimes has, q≠8191 → ∀ k∈extendedSmallFactorCofactors,
      let x := q*k-1
      1310719<x → x≤57600000 → x∈oddFour29179ExtendedCandidates has ∨
        ∃ d∈({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 83,
           101, 103, 107, 109, 113, 127, 137, 139, 151, 191, 199, 211, 229, 241, 263, 277, 293,
           353, 389, 461, 503, 631, 673, 743, 787, 919, 929, 967, 1033, 1103, 1229, 1277, 1289,
           1361, 1787, 3307, 3407} : Finset ℕ), 1<d ∧ d<x ∧ d∣x := by
  cases has <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem extended_large_factor_table (has : Bool) :
    ∀ q∈(oddFour29179IntermediateCandidates has).erase 1048447 ∪ oddFour29179ExtendedCandidates has,
      ∀ k∈extendedLargeFactorCofactors,
        let x := q*k-1
        1310719<x → x≤57600000 → x∈oddFour29179ExtendedCandidates has ∨
          ∃ d∈({5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 73, 79, 83, 89, 97,
             101, 107, 113, 127, 131, 137, 179, 191, 211, 313, 317, 367, 439, 541, 757, 761, 883,
             971, 1051, 1447, 1483, 1511, 1657, 2273, 2843} : Finset ℕ), 1<d ∧ d<x ∧ d∣x := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_extended_support {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short8191 : 163819∈P ∨ 262111∈P)
    (mem : r∈P) (large : 1310719<r) (small : r≤57600000) :
    r∈oddFour29179ExtendedCandidates (decide (163819∈P)) := by
  let has163819 := decide (163819∈P)
  obtain ⟨close, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have p8191 : Nat.Prime 8191 := by norm_num
  have occupied (p : ℕ) (hp : p∈P) (divides : 8191∣p+1) : p=163819 ∨ p=262111 := by
    rcases short8191 with h | h
    · exact Or.inl (unique 8191 p8191 (by decide) (by decide) p hp 163819 h divides (by decide))
    · exact Or.inr (unique 8191 p8191 (by decide) (by decide) p hp 262111 h divides (by decide))
  have no1048447 : 1048447∉P := by
    intro hp
    rcases occupied 1048447 hp (by decide) with same | same <;> omega
  induction r using Nat.strong_induction_on with
  | h r earlier =>
    obtain ⟨rp, r2⟩ := prime r mem
    by_contra missing
    apply missing (Finset.mem_union_left _ (smooth_extended_candidate rp
      (prime_mod_six_of_no2mod3 rp (by omega) (no2mod3 r mem)) large small ?_))
    intro q qp q2 divides
    by_contra q5
    have ordinary : q∉({5}:Finset ℕ) := by simpa using q5
    have qMem := close q qp q2 ordinary r mem divides
    have qNot8191 : q≠8191 := by
      rintro rfl
      rcases occupied r mem divides with same | same <;> omega
    have q3 : q≠3 := by
      rintro rfl
      exact no2mod3 r mem (by omega)
    have qLarge : 3<q := by have := qp.two_le; omega
    have qRem := prime_mod_six_of_no2mod3 qp qLarge (no2mod3 q qMem)
    have twice := child_size rp r2 qp q2 (by simpa only [Nat.add_comm] using divides)
    obtain ⟨k, shift⟩ := divides
    have rem := cofactor_mod_six rp (by omega) (no2mod3 r mem) qRem shift
    have exactShift : q*k-1=r := by rw [←shift, Nat.add_sub_cancel]
    have allowed (qFloor : 997≤q) (kSmall : k<511696) : k∈oddFour29179LargeCofactors has163819 :=
      five_odd_four_29179_large_cofactors prime balance no2mod3 no313
        classified mem qp qFloor shift rem kSmall
    by_cases qSmall : q<255848
    · have available := five_odd_four_29179_available_low_shift_factor prime balance no2mod3 no313
        classified mem (by omega) qSmall qp q2 q5 ⟨k,shift⟩
      have qFloor := oddFour29179_available_shift_factor_floor has163819 q available
      have short : k<11523 := by
        by_contra! h
        have tooBig : 4999*11523≤q*k := Nat.mul_le_mul qFloor h
        omega
      have smallCofactor := extended_small_factor_cofactors has163819 k (allowed (by omega) (by omega)) short
      have entry := extended_small_factor_table has163819 q available qNot8191 k smallCofactor
      dsimp only at entry
      rw [exactShift] at entry
      exact missing (prime_in_candidate_table rp (entry large small))
    · have short : k<226 := by
        by_contra! h
        have tooBig : 255848*226≤q*k := Nat.mul_le_mul (by omega) h
        omega
      have largeCofactor := extended_large_factor_cofactors has163819 k (allowed (by omega) (by omega)) short
      have known : q∈(oddFour29179IntermediateCandidates has163819).erase 1048447 ∪
          oddFour29179ExtendedCandidates has163819 := by
        by_cases intermediate : q≤1310719
        · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun same => no1048447 (same ▸ qMem), ?_⟩)
          exact five_odd_four_29179_intermediate_support prime balance no2mod3 no313 classified
            qMem (by omega) intermediate
        · exact Finset.mem_union_right _ (earlier q (by omega) qMem (by omega) (by omega))
      have entry := extended_large_factor_table has163819 q known k largeCofactor
      dsimp only at entry
      rw [exactShift] at entry
      exact missing (prime_in_candidate_table rp (entry large small))

set_option maxRecDepth 16000 in
theorem oddFour29179ExtendedCandidates_card :
    (oddFour29179ExtendedCandidates false).card = 67 ∧
      (oddFour29179ExtendedCandidates true).card = 65 := by decide +kernel

end Erdos1052.ForcedCore
