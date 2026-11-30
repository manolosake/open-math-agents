import research.erdos1052.FiveOddFourDeepChainSuppliers
import research.erdos1052.FiveDenseSmallSupport

/-! Simple suppliers above 62497 and its smallest candidate. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)

private theorem five_power_62497 : (5:ZMod 62497)^4464=62496 := by
  have step1 : (5:ZMod 62497)^1=5 := by simp
  have step2 : (5:ZMod 62497)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) step1 (by decide +kernel)
  have step4 : (5:ZMod 62497)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) step2 (by decide +kernel)
  have step8 : (5:ZMod 62497)^8=15643 :=
    dense_square_append_digit (n:=4) (bit:=0) step4 (by decide +kernel)
  have step17 : (5:ZMod 62497)^17=13476 :=
    dense_square_append_digit (n:=8) (bit:=1) step8 (by decide +kernel)
  have step34 : (5:ZMod 62497)^34=48791 :=
    dense_square_append_digit (n:=17) (bit:=0) step17 (by decide +kernel)
  have step69 : (5:ZMod 62497)^69=4767 :=
    dense_square_append_digit (n:=34) (bit:=1) step34 (by decide +kernel)
  have step139 : (5:ZMod 62497)^139=1899 :=
    dense_square_append_digit (n:=69) (bit:=1) step69 (by decide +kernel)
  have step279 : (5:ZMod 62497)^279=31869 :=
    dense_square_append_digit (n:=139) (bit:=1) step139 (by decide +kernel)
  have step558 : (5:ZMod 62497)^558=56911 :=
    dense_square_append_digit (n:=279) (bit:=0) step279 (by decide +kernel)
  have step1116 : (5:ZMod 62497)^1116=17393 :=
    dense_square_append_digit (n:=558) (bit:=0) step558 (by decide +kernel)
  have step2232 : (5:ZMod 62497)^2232=30969 :=
    dense_square_append_digit (n:=1116) (bit:=0) step1116 (by decide +kernel)
  exact dense_square_append_digit (n:=2232) (bit:=0) step2232 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_62497_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : e%8=4) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 62497∈P) : ∃ r∈P, 62497∣r+1 ∧ (r=1249939 ∨ 4999759≤r) := by
  have nb : ¬62497∣2^a+1 :=
    odd_binary_blocked_by_period (m:=217) (by decide +kernel) (by decide) (by decide)
  have nf : ¬62497∣1+5^e := by
    intro h
    have z := (ZMod.natCast_eq_zero_iff (1+5^e) 62497).mpr h
    push_cast at z
    have neg : (5:ZMod 62497)^e=-1 := by linear_combination z
    have oddIndex : Odd (e/4) := Nat.odd_iff.mpr (by omega)
    have raised : (5:ZMod 62497)^(e*1116)=1 := by
      rw [pow_mul,neg,(show Even (1116:ℕ) by decide).neg_one_pow]
    have expEq : e*1116=4464*(e/4) := by omega
    have modular : (5:ZMod 62497)^4464=-1 := five_power_62497.trans (by decide)
    rw [expEq,pow_mul,modular,oddIndex.neg_one_pow] at raised
    exact (by decide : (-1:ZMod 62497)≠1) raised
  have table : ∀ j : Fin 80, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=20 ∨ ∃ d∈({5,7,11,31}:Finset ℕ), 1<d ∧ d<62497*j.val-1 ∧ d∣62497*j.val-1 := by
    decide +kernel
  exact five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem
    (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_1249939_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 1249939∣r+1) : 9999511≤r := by
  have table : ∀ j : Fin 8, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({83}:Finset ℕ), 1<d ∧ d<1249939*j.val-1 ∧ d∣1249939*j.val-1 := by
    decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide) div
    table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

set_option maxRecDepth 16000 in
theorem five_odd_four_1249939_refined_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 1249939∣r+1) (lo : 9999511≤r) : r=9999511 ∨ 182491093≤r := by
  have table : ∀ j : Fin 146, j.val%6=2 → 8≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=8 ∨ ∃ d∈({7,13,29,83,397,2551}:Finset ℕ), 1<d ∧ d<1249939*j.val-1 ∧ d∣1249939*j.val-1 :=
    by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lo table

theorem five_odd_four_9999511_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 9999511∣r+1) : 319984351≤r := by
  have table : ∀ j : Fin 32, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({7,11,2039}:Finset ℕ), 1<d ∧ d<9999511*j.val-1 ∧ d∣9999511*j.val-1 :=
    by decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide)
    div table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

end Erdos1052.ForcedCore
