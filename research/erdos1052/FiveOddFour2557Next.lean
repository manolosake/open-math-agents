import research.erdos1052.FiveOddFour5839Next
import research.erdos1052.FiveTerminalSeededSupplier
import research.erdos1052.FiveDenseSmallSupport

/-! Supplier restrictions for 2557 and the smallest prime that can supply it. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_2557_occupies_1279 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (p2557 : 2557∈P) : ∀ r∈P, 1279∣r+1 → r=2557 := by
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  intro r hr div
  exact unique 1279 (by norm_num) (by decide) (by decide) r hr 2557 p2557 div (by decide)

private theorem power_2557_2 : (2:ZMod 2557)^1278=2556 := by
  have h0 : (2:ZMod 2557)^1=2 := by simp
  have h1 : (2:ZMod 2557)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 2557)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 2557)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 2557)^19=103 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 2557)^39=762 :=
    dense_square_append_digit (n:=19) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 2557)^79=410 :=
    dense_square_append_digit (n:=39) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 2557)^159=1233 :=
    dense_square_append_digit (n:=79) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 2557)^319=305 :=
    dense_square_append_digit (n:=159) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 2557)^639=1946 :=
    dense_square_append_digit (n:=319) (bit:=1) h8 (by decide +kernel)
  exact dense_square_append_digit (n:=639) (bit:=0) h9 (by decide +kernel)

private theorem power_5113_2 : (2:ZMod 5113)^142=71 := by
  have h0 : (2:ZMod 5113)^1=2 := by simp
  have h1 : (2:ZMod 5113)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 5113)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 5113)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 5113)^17=3247 :=
    dense_square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 5113)^35=6 :=
    dense_square_append_digit (n:=17) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 5113)^71=72 :=
    dense_square_append_digit (n:=35) (bit:=1) h5 (by decide +kernel)
  exact dense_square_append_digit (n:=71) (bit:=0) h6 (by decide +kernel)

private theorem power_5113_5 : (5:ZMod 5113)^568=71 := by
  have h0 : (5:ZMod 5113)^1=5 := by simp
  have h1 : (5:ZMod 5113)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 5113)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 5113)^8=2037 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 5113)^17=3404 :=
    dense_square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 5113)^35=677 :=
    dense_square_append_digit (n:=17) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 5113)^71=1021 :=
    dense_square_append_digit (n:=35) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 5113)^142=4502 :=
    dense_square_append_digit (n:=71) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 5113)^284=72 :=
    dense_square_append_digit (n:=142) (bit:=0) h7 (by decide +kernel)
  exact dense_square_append_digit (n:=284) (bit:=0) h8 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_2557_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 2557∈P) : ∃ r∈P, 2557∣r+1 ∧ (r=5113 ∨ 127849≤r) := by
  have nb : ¬2557∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=1278) (power_2557_2.trans (by decide))
      (by decide) odd (by decide)
  have nf : ¬2557∣1+5^e := by
    intro h
    exact (by decide : ¬8∣2557-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 50, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({5,7,11}:Finset ℕ), 1<d ∧ d<2557*j.val-1 ∧ d∣2557*j.val-1 := by
    decide +kernel
  simpa only [show 2557*2-1=5113 by decide, show 2557*50-1=127849 by decide] using
    five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_5113_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (a3 : ¬3∣a) (e3 : ¬3∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 5113∈P) : ∃ r∈P, 5113∣r+1 ∧ (r=40903 ∨ 102259≤r) := by
  have nb : ¬5113∣2^a+1 := by
    apply no_seed_of_three_in_order (b:=2) (m:=142) a3
    · change (2:ZMod 5113)^(3*142)=1
      rw [pow_mul',power_5113_2]
      decide +kernel
    · change (2:ZMod 5113)^142≠1
      rw [power_5113_2]
      decide +kernel
  have nf : ¬5113∣1+5^e := by
    intro h
    apply no_seed_of_three_in_order (b:=5) (m:=568) e3 _ _
      (by simpa only [Nat.add_comm 1 (5^e)] using h)
    · change (5:ZMod 5113)^(3*568)=1
      rw [pow_mul',power_5113_5]
      decide +kernel
    · change (5:ZMod 5113)^568≠1
      rw [power_5113_5]
      decide +kernel
  have table : ∀ j : Fin 20, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=8 ∨ ∃ d∈({5}:Finset ℕ), 1<d ∧ d<5113*j.val-1 ∧ d∣5113*j.val-1 := by
    decide +kernel
  simpa only [show 5113*8-1=40903 by decide, show 5113*20-1=102259 by decide] using
    five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

end Erdos1052.ForcedCore
