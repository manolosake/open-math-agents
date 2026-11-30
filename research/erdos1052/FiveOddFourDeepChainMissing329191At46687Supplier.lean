import research.erdos1052.FiveOddFourDeepChainMissing329191At46687Certificate
import research.erdos1052.FiveOddFourDeepChainMissing41149At46687Supplier
import research.erdos1052.FiveDenseNamedSuppliers

/-! The exact supplier of 41149 and the next cofactor gap in the 46687 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)
open Erdos1052.DenseSmallSupport (dense_no_seed_period)

set_option maxRecDepth 16000 in
theorem five_odd_four_329191_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (present : 329191∈P) :
    ∃ r∈P, 329191∣r+1 ∧ (r=16459549 ∨ 26335279≤r) := by
  have pp := (prime _ present).1
  have binarySquare : (113710:ZMod 329191)^2=2 := by decide +kernel
  have fiveSquare : (97037:ZMod 329191)^2=5 := by decide +kernel
  have binaryObstruction : ¬329191∣2^a+1 :=
    five_odd_four_no_binary_seed_of_square_root pp 113710 binarySquare
      (by decide) (m:=164595) (by decide) (by decide) (by decide)
  have fiveNonzero : (97037:ZMod 329191)≠0 := by decide +kernel
  have fivePeriod : (5:ZMod 329191)^(1*164595)=1 := by
    rw [one_mul,←fiveSquare,←pow_mul]
    exact @ZMod.pow_card_sub_one_eq_one 329191 ⟨pp⟩ (97037:ZMod 329191) fiveNonzero
  have fiveObstruction : ¬329191∣1+5^e :=
    dense_no_seed_period (by decide) fivePeriod (one_dvd e) (by decide)
  have table : ∀ j : Fin 80, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=50 ∨ ∃ d∈({7,11,13,59}:Finset ℕ),
        1<d ∧ d<329191*j.val-1 ∧ d∣329191*j.val-1 := by decide +kernel
  exact five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core present
    (by decide) (by decide) binaryObstruction fiveObstruction table

theorem five_odd_four_41149_supplied_by_329191_at_46687 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (p46687 : 46687∈P)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p) :
    329191∈P ∧ (∀ r∈P, 41149∣r+1 → r=329191) ∧
      (∃ r∈P, 329191∣r+1 ∧ (r=16459549 ∨ 26335279≤r)) := by
  have present : 329191∈P := by
    by_contra absent
    exact five_odd_four_deep_chain_excludes_absence_of_329191_at_46687
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      p46687 source2557 source2539 source8191 source19477 absent
  have p41149 := (five_odd_four_823_supplied_by_41149_at_46687
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    p46687 source2557 source2539 source8191 source19477).1
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine ⟨present,?_,five_odd_four_329191_supplier_cases prime balance no2mod3 core present⟩
  intro r hr div
  exact unique 41149 (prime _ p41149).1 (by decide) (by decide) r hr 329191 present div (by decide)

end Erdos1052.ForcedCore
