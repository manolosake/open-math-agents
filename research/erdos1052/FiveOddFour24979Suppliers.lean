import research.erdos1052.FiveOddFourDeepChainSuppliers
import research.erdos1052.FiveDenseSmallSupport

/-! Simple suppliers above 24979 and the smallest candidates. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)

private theorem binary_power_24979 : (2:ZMod 24979)^8326=18487 := by
  have step1 : (2:ZMod 24979)^1=2 := by simp
  have step2 : (2:ZMod 24979)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) step1 (by decide +kernel)
  have step4 : (2:ZMod 24979)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) step2 (by decide +kernel)
  have step8 : (2:ZMod 24979)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) step4 (by decide +kernel)
  have step16 : (2:ZMod 24979)^16=15578 :=
    dense_square_append_digit (n:=8) (bit:=0) step8 (by decide +kernel)
  have step32 : (2:ZMod 24979)^32=3099 :=
    dense_square_append_digit (n:=16) (bit:=0) step16 (by decide +kernel)
  have step65 : (2:ZMod 24979)^65=23730 :=
    dense_square_append_digit (n:=32) (bit:=1) step32 (by decide +kernel)
  have step130 : (2:ZMod 24979)^130=11303 :=
    dense_square_append_digit (n:=65) (bit:=0) step65 (by decide +kernel)
  have step260 : (2:ZMod 24979)^260=15203 :=
    dense_square_append_digit (n:=130) (bit:=0) step130 (by decide +kernel)
  have step520 : (2:ZMod 24979)^520=522 :=
    dense_square_append_digit (n:=260) (bit:=0) step260 (by decide +kernel)
  have step1040 : (2:ZMod 24979)^1040=22694 :=
    dense_square_append_digit (n:=520) (bit:=0) step520 (by decide +kernel)
  have step2081 : (2:ZMod 24979)^2081=1228 :=
    dense_square_append_digit (n:=1040) (bit:=1) step1040 (by decide +kernel)
  have step4163 : (2:ZMod 24979)^4163=18488 :=
    dense_square_append_digit (n:=2081) (bit:=1) step2081 (by decide +kernel)
  exact dense_square_append_digit (n:=4163) (bit:=0) step4163 (by decide +kernel)

private theorem binary_power_49957 : (2:ZMod 49957)^8326=49956 := by
  have step1 : (2:ZMod 49957)^1=2 := by simp
  have step2 : (2:ZMod 49957)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) step1 (by decide +kernel)
  have step4 : (2:ZMod 49957)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) step2 (by decide +kernel)
  have step8 : (2:ZMod 49957)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) step4 (by decide +kernel)
  have step16 : (2:ZMod 49957)^16=15579 :=
    dense_square_append_digit (n:=8) (bit:=0) step8 (by decide +kernel)
  have step32 : (2:ZMod 49957)^32=14135 :=
    dense_square_append_digit (n:=16) (bit:=0) step16 (by decide +kernel)
  have step65 : (2:ZMod 49957)^65=40364 :=
    dense_square_append_digit (n:=32) (bit:=1) step32 (by decide +kernel)
  have step130 : (2:ZMod 49957)^130=4855 :=
    dense_square_append_digit (n:=65) (bit:=0) step65 (by decide +kernel)
  have step260 : (2:ZMod 49957)^260=41278 :=
    dense_square_append_digit (n:=130) (bit:=0) step130 (by decide +kernel)
  have step520 : (2:ZMod 49957)^520=39842 :=
    dense_square_append_digit (n:=260) (bit:=0) step260 (by decide +kernel)
  have step1040 : (2:ZMod 49957)^1040=1289 :=
    dense_square_append_digit (n:=520) (bit:=0) step520 (by decide +kernel)
  have step2081 : (2:ZMod 49957)^2081=25880 :=
    dense_square_append_digit (n:=1040) (bit:=1) step1040 (by decide +kernel)
  have step4163 : (2:ZMod 49957)^4163=1802 :=
    dense_square_append_digit (n:=2081) (bit:=1) step2081 (by decide +kernel)
  exact dense_square_append_digit (n:=4163) (bit:=0) step4163 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_24979_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (a3 : ¬3∣a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 24979∈P) : ∃ r∈P, 24979∣r+1 ∧ (r=49957 ∨ 199831≤r) := by
  have nb : ¬24979∣2^a+1 := by
    apply no_seed_of_three_in_order (b:=2) (m:=8326) a3
    · change (2:ZMod 24979)^(3*8326)=1
      rw [pow_mul',binary_power_24979]
      decide +kernel
    · change (2:ZMod 24979)^8326≠1
      rw [binary_power_24979]
      decide +kernel
  have nf : ¬24979∣1+5^e := by
    intro h
    exact (by decide : ¬8∣24979-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 8, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈(∅:Finset ℕ), 1<d ∧ d<24979*j.val-1 ∧ d∣24979*j.val-1 := by decide +kernel
  exact five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem
    (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_49957_needs_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 49957∈P) : ∃ r∈P, 49957∣r+1 ∧ 2497849≤r := by
  have nb : ¬49957∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=8326) (binary_power_49957.trans (by decide))
      (by decide) odd (by decide)
  have nf : ¬49957∣1+5^e := by
    intro h
    exact (by decide : ¬8∣49957-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 50, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5,11,13,277}:Finset ℕ), 1<d ∧ d<49957*j.val-1 ∧ d∣49957*j.val-1 := by
    decide +kernel
  obtain ⟨r,hr,div,hit|large⟩ := five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem
    (by decide) (by decide) nb nf table
  · exact (((prime r hr).1.ne_zero) (by simpa using hit)).elim
  · exact ⟨r,hr,div,large⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_199831_needs_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 199831∈P) : ∃ r∈P, 199831∣r+1 ∧ 72338821≤r := by
  have nb : ¬199831∣2^a+1 :=
    five_odd_four_no_binary_seed_of_square_root (m:=99915) (prime _ mem).1 88364
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have nf : ¬199831∣1+5^e := by
    intro h
    exact (by decide : ¬8∣199831-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 362, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5,7,11,13,19,37,79,83,223,617,3217}:Finset ℕ),
        1<d ∧ d<199831*j.val-1 ∧ d∣199831*j.val-1 := by decide +kernel
  obtain ⟨r,hr,div,hit|large⟩ := five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem
    (by decide) (by decide) nb nf table
  · exact (((prime r hr).1.ne_zero) (by simpa using hit)).elim
  · exact ⟨r,hr,div,large⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_24979_refined_high_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 24979∣r+1) (lo : 199831≤r) : r=199831 ∨ 1998319≤r := by
  have table : ∀ j : Fin 80, j.val%6=2 → 8≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=8 ∨ ∃ d∈({13,17,29}:Finset ℕ), 1<d ∧ d<24979*j.val-1 ∧ d∣24979*j.val-1 := by
    decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lo table

set_option maxRecDepth 16000 in
theorem five_odd_four_49957_refined_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 49957∣r+1) (lo : 2497849≤r) : r=2497849 ∨ 25577983≤r := by
  have table : ∀ j : Fin 512, j.val%6=2 → 50≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=50 ∨ ∃ d∈({5,7,11,13,17,23,97,2663,3881}:Finset ℕ),
        1<d ∧ d<49957*j.val-1 ∧ d∣49957*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lo table

set_option maxRecDepth 16000 in
theorem five_odd_four_2497849_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 2497849∣r+1) : 304737577≤r := by
  have table : ∀ j : Fin 122, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({7,11,23,61,229,971}:Finset ℕ), 1<d ∧ d<2497849*j.val-1 ∧ d∣2497849*j.val-1 := by decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide)
    div table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

end Erdos1052.ForcedCore
