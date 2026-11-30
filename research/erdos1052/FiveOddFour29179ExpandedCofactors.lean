import research.erdos1052.FiveOddFour29179LargeSupplierFloors
import research.erdos1052.FiveOddFour29179ProfileSupport

/-! Classify larger cofactors using the intermediate support in the 29179 case. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private def longChainAvailablePrimes (early : Bool) : Finset ℕ :=
  (oddFour29179AvailableLargeCofactorPrimes early).erase 8191 ∪
    oddFour29179CandidatesToProfileCutoff early

private def expandedCommonCofactors : Finset ℕ :=
  {2, 8, 20, 32, 50, 80, 128, 200, 320, 500, 512, 800, 1250, 1280, 2000, 2048, 3200, 5000, 5120,
   8000, 8192, 9998, 10238, 12500, 12800, 20000, 20480, 25406, 25598, 31250, 32000, 32768, 38954,
   39992, 40952, 40958, 50000, 51200, 58358, 80000, 81920, 82298, 99914, 99980, 99998, 101624, 102380,
   102392, 124994, 125000, 128000, 131072, 155816, 159968, 159998, 163808, 163832, 163838, 200000,
   204800, 233432, 249950, 253898, 254060, 255698, 255950, 255980, 312500, 320000, 327680, 329192,
   389540, 398798, 399656, 399920, 399992, 399998, 406496, 409520, 409568, 409580, 409586, 499976,
   500000, 511694, 512000, 524288, 583580, 623264, 635150, 639872, 639950, 639992, 655232, 655328,
   655352, 658382, 779078, 781250, 800000, 819158, 819200, 822980, 933728, 973850, 999140, 999800,
   999980, 1015592, 1016240, 1022792, 1023800, 1023920, 1023950, 1048574, 1246526, 1249940, 1250000,
   1270298, 1279898, 1280000, 1310702, 1310720, 1316768, 1458950, 1558160, 1595192, 1598624, 1599680,
   1599968, 1599980, 1599992, 1599998, 1625984, 1638080, 1638272, 1638314, 1638320, 1638344, 1638380,
   1999904, 1999958, 2000000, 2046776, 2047898, 2048000, 2057450, 2097146, 2097152, 2334320, 2493056,
   2497850, 2499500, 2499878, 2499950, 2499998, 2538980, 2540600, 2556980, 2559488, 2559500, 2559800,
   2559968, 2620928, 2621312, 2621408, 2621438}

def oddFour29179ExpandedCofactors (early : Bool) : Finset ℕ :=
  expandedCommonCofactors ∪ (if early then {327638, 1310552}
    else {524222, 1048442, 2096888})

set_option maxRecDepth 16000 in
theorem oddFour29179ExpandedCofactors_card :
    (oddFour29179ExpandedCofactors true).card=169 ∧ (oddFour29179ExpandedCofactors false).card=170 := by
  decide +kernel

private def longChainCommonAdditionalCofactors : Finset ℕ :=
  {2633528, 2633534, 3116312, 3124850, 3125000, 3200000, 3276632, 3276800, 3291920, 3734912, 3895400,
   3987980, 3996560, 3999200, 3999914, 3999920, 3999950, 3999980, 4062368, 4064960, 4091168, 4095200,
   4095680, 4095800, 4095860, 4095950, 4194296, 4986104, 4995698, 4999760, 4999898, 4999994, 5000000,
   5081192, 5116940, 5119592, 5120000, 5241854, 5242808, 5242880, 5267072, 5835800, 6232640, 6248750,
   6249998, 6347450, 6351500, 6380768, 6392450, 6394496, 6398720, 6398750, 6399500, 6399872, 6399920,
   6399968, 6399992, 6503936, 6552320, 6553088, 6553256, 6553280, 6553376, 6553520, 6553598, 6583820,
   6583838, 7790780, 7812500, 7999616, 7999832, 7999898, 8000000, 8187104, 8190398, 8191580, 8191592,
   8191598, 8192000, 8229800, 8388584, 8388608, 9337280, 9738500, 9969950, 9972206, 9972224, 9991400,
   9998000, 9999512, 9999518, 9999800, 9999950, 9999992, 9999998, 10155920, 10162382, 10162400,
   10227920, 10237952, 10238000, 10239200, 10239500, 10239650, 10239872, 10483712, 10485248, 10485614,
   10485632, 10485740, 10485752, 10534112, 10534136, 12465248, 12465260, 12499400, 12500000, 12702980,
   12792350, 12798980, 12800000, 13106528, 13107020, 13107200, 13167680, 14589500, 14939648, 15581600,
   15624998, 15878750, 15951920, 15986240, 15996800, 15998750, 15999656, 15999680, 15999800, 15999920,
   15999980, 16249472, 16259840, 16364672, 16380794, 16380800, 16382720, 16383140, 16383200, 16383440,
   16383800, 16459550, 16777184, 19476950, 19531250, 19944416, 19982792, 19999022, 19999040, 19999580,
   19999592, 19999976, 19999982, 20000000, 20324768, 20467760, 20478368, 20478950, 20478980, 20480000,
   20574500, 20967416, 20971226, 20971232, 20971460, 20971502, 20971520, 21068288, 23343200, 24346250,
   24930518, 24930560, 24978500}

def oddFour29179LongChainCofactors (early : Bool) : Finset ℕ :=
  oddFour29179ExpandedCofactors early ∪ longChainCommonAdditionalCofactors ∪
    (if early then {3276380, 5242208, 8190950, 13105520, 20968832}
     else {4193768, 5242220, 8387552, 10484420, 13105550, 16775072, 20968880})

set_option maxRecDepth 24000 in
theorem oddFour29179LongChainCofactors_card :
    (oddFour29179LongChainCofactors true).card=355 ∧ (oddFour29179LongChainCofactors false).card=358 := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem long_chain_pure_cofactors (early : Bool) : ∀ i : Fin 26, ∀ j : Fin 12,
    let value := 2^i.val*5^j.val
    value<4999^2 → value%6=2 → value∈oddFour29179LongChainCofactors early := by
  cases early <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem long_chain_ordinary_cofactors (early : Bool) :
    ∀ i : Fin 13, ∀ j : Fin 6, ∀ d∈longChainAvailablePrimes early,
      let value := 2^i.val*5^j.val*d
      value<4999^2 → value%6=2 → value∈oddFour29179LongChainCofactors early := by
  cases early <;> decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_long_chain_cofactors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (large : 262111<r)
    (shift : r+1=q*k) (res : k%6=2) (small : k<4999^2) :
    k∈oddFour29179LongChainCofactors (decide (163819∈P)) := by
  let early := decide (163819∈P)
  let free := longChainAvailablePrimes early
  let evenFree := ordCompl[2] k
  let rest := ordCompl[5] evenFree
  obtain ⟨close, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have floor (b : Bool) : ∀ d∈longChainAvailablePrimes b, 4999≤d := by
    cases b <;> decide +kernel
  have admissible : ∀ d∈k.primeFactors, d=2 ∨ d=5 ∨ d∈free := by
    intro d factor
    by_cases d2 : d=2
    · exact Or.inl d2
    by_cases d5 : d=5
    · exact Or.inr (Or.inl d5)
    apply Or.inr
    apply Or.inr
    obtain ⟨dp, dk, _⟩ := Nat.mem_primeFactors.mp factor
    have even : 2∣k := ⟨k/2, by omega⟩
    have dn2 : ¬d∣2 := fun h => d2 ((Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp h)
    have twice := Nat.le_of_dvd (show 0<k by omega)
      ((dp.coprime_iff_not_dvd.mpr dn2).mul_dvd_of_dvd_of_dvd dk even)
    have dCap : d≤57600000 := by omega
    have divides : d∣r+1 := by rw [shift]; exact dk.mul_left q
    have ordinary : d∉({5} : Finset ℕ) := by simpa using d5
    by_cases low : d<255848
    · have no8191 : d≠8191 := by
        rintro rfl
        rcases short with h | h
        · have equal := unique 8191 dp d2 ordinary r mem 163819 h divides (by decide)
          omega
        · have equal := unique 8191 dp d2 ordinary r mem 262111 h divides (by decide)
          omega
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨no8191,
        five_odd_four_29179_available_low_shift_factor prime balance no2mod3 no313 classified
          mem (by omega) low dp d2 d5 divides⟩)
    · have actual := close d dp d2 ordinary r mem divides
      have allowed := five_odd_four_29179_support_to_profile_cutoff prime balance no2mod3 no313
        classified short actual (by omega) (by omega)
      exact Finset.mem_union_right _ allowed
  have residual : rest∈insert 1 free :=
    cofactor_ordCompl_mem (minimum:=4999) (by omega)
      small (floor early) admissible
  have iBound : k.factorization 2<26 :=
    (Nat.factorization_le_of_le_pow (show k≤(2:ℕ)^25 by omega)).trans_lt (by decide)
  have jBound : evenFree.factorization 5<12 :=
    (Nat.factorization_le_of_le_pow (show evenFree≤(5:ℕ)^11 from
      (Nat.ordCompl_le k 2).trans (by omega))).trans_lt (by decide)
  have formula : 2^(k.factorization 2)*5^(evenFree.factorization 5)*rest=k := by
    rw [mul_assoc, show 5^(evenFree.factorization 5)*rest=evenFree from
      Nat.ordProj_mul_ordCompl_eq_self evenFree 5]
    exact Nat.ordProj_mul_ordCompl_eq_self k 2
  rcases Finset.mem_insert.mp residual with one | ordinary
  · have value : 2^(k.factorization 2)*5^(evenFree.factorization 5)=k := by
      simpa only [one, mul_one] using formula
    have checked := long_chain_pure_cofactors early ⟨_, iBound⟩ ⟨_, jBound⟩
    change 2^(k.factorization 2)*5^(evenFree.factorization 5)<4999^2 →
      (2^(k.factorization 2)*5^(evenFree.factorization 5))%6=2 →
      2^(k.factorization 2)*5^(evenFree.factorization 5)∈oddFour29179LongChainCofactors early at checked
    rw [value] at checked
    exact checked small res
  · have narrow : 2^(k.factorization 2)*5^(evenFree.factorization 5)<4999 := by
      have lower := Nat.mul_le_mul_left
        (2^(k.factorization 2)*5^(evenFree.factorization 5)) (floor early _ ordinary)
      rw [formula] at lower
      omega
    have twoLe : 2^(k.factorization 2) ≤ 2^(k.factorization 2)*5^(evenFree.factorization 5) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have fiveLe : 5^(evenFree.factorization 5) ≤ 2^(k.factorization 2)*5^(evenFree.factorization 5) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have iSmall : k.factorization 2<13 := by
      by_contra! larger
      have lower := Nat.pow_le_pow_right (by decide : 0<2) larger
      omega
    have jSmall : evenFree.factorization 5<6 := by
      by_contra! larger
      have lower := Nat.pow_le_pow_right (by decide : 0<5) larger
      omega
    have checked := long_chain_ordinary_cofactors early ⟨_, iSmall⟩ ⟨_, jSmall⟩ rest ordinary
    change 2^(k.factorization 2)*5^(evenFree.factorization 5)*rest<4999^2 →
      (2^(k.factorization 2)*5^(evenFree.factorization 5)*rest)%6=2 →
      2^(k.factorization 2)*5^(evenFree.factorization 5)*rest∈oddFour29179LongChainCofactors early at checked
    rw [formula] at checked
    exact checked small res


set_option maxRecDepth 24000 in
private theorem long_chain_cofactors_below_expanded_cutoff (early : Bool) :
    ∀ k∈oddFour29179LongChainCofactors early, k<2621440 → k∈oddFour29179ExpandedCofactors early := by
  cases early <;> decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_expanded_cofactors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (large : 262111<r)
    (shift : r+1=q*k) (res : k%6=2) (small : k<2621440) :
    k∈oddFour29179ExpandedCofactors (decide (163819∈P)) := by
  have wide := five_odd_four_29179_long_chain_cofactors prime balance no2mod3 no313
    classified short mem large shift res (small.trans (by decide))
  exact long_chain_cofactors_below_expanded_cutoff _ k wide small

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_expanded_supplier_cases {a e r q cutoff : ℕ} {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (qp : q.Prime)
    (qmin : 163819≤q) (qres : q%6=1) (divides : q∣r+1) (cut : cutoff≤2621440)
    (table : ∀ k∈oddFour29179ExpandedCofactors (decide (163819∈P)), k<cutoff → ¬q∣k →
      q*k-1∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives ∨ q*cutoff-1≤r := by
  have size := child_size (prime r mem).1 (prime r mem).2 qp (by omega)
    (by simpa only [Nat.add_comm 1 r] using divides)
  have large : 262111<r := by omega
  exact five_odd_four_supplier_cases_from_cofactors
    (cofactors:=oddFour29179ExpandedCofactors (decide (163819∈P))) (cutoff:=cutoff)
    prime balance no2mod3 mem qp (by omega) qres divides
    (fun _ shift res small => five_odd_four_29179_expanded_cofactors prime balance no2mod3 no313
      classified short mem large shift res (small.trans_le cut)) table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_long_chain_supplier_cases {a e r q cutoff : ℕ} {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (qp : q.Prime)
    (qmin : 163819≤q) (qres : q%6=1) (divides : q∣r+1) (cut : cutoff≤4999^2)
    (table : ∀ k∈oddFour29179LongChainCofactors (decide (163819∈P)), k<cutoff → ¬q∣k →
      q*k-1∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives ∨ q*cutoff-1≤r := by
  have size := child_size (prime r mem).1 (prime r mem).2 qp (by omega)
    (by simpa only [Nat.add_comm 1 r] using divides)
  have large : 262111<r := by omega
  exact five_odd_four_supplier_cases_from_cofactors
    (cofactors:=oddFour29179LongChainCofactors (decide (163819∈P))) (cutoff:=cutoff)
    prime balance no2mod3 mem qp (by omega) qres divides
    (fun _ shift res small => five_odd_four_29179_long_chain_cofactors prime balance no2mod3 no313
      classified short mem large shift res (small.trans_le cut)) table

end Erdos1052.ForcedCore
