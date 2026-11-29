import research.erdos1052.FiveOddFour5839Next
import research.erdos1052.FiveTerminalSeededSupplier
import research.erdos1052.FiveDenseSmallSupport

/-! Supplier restrictions for 2539 and the smallest prime that can supply it. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)

private theorem power_2539_2 : (2:ZMod 2539)^846=306 := by
  have h0 : (2:ZMod 2539)^1=2 := by simp
  have h1 : (2:ZMod 2539)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 2539)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 2539)^13=575 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 2539)^26=555 :=
    dense_square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 2539)^52=806 :=
    dense_square_append_digit (n:=26) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 2539)^105=1843 :=
    dense_square_append_digit (n:=52) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 2539)^211=1473 :=
    dense_square_append_digit (n:=105) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 2539)^423=307 :=
    dense_square_append_digit (n:=211) (bit:=1) h7 (by decide +kernel)
  exact dense_square_append_digit (n:=423) (bit:=0) h8 (by decide +kernel)

private theorem power_5077_2 : (2:ZMod 5077)^2538=5076 := by
  have h0 : (2:ZMod 5077)^1=2 := by simp
  have h1 : (2:ZMod 5077)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 5077)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 5077)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 5077)^19=1357 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 5077)^39=2073 :=
    dense_square_append_digit (n:=19) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 5077)^79=4374 :=
    dense_square_append_digit (n:=39) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 5077)^158=1740 :=
    dense_square_append_digit (n:=79) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 5077)^317=3416 :=
    dense_square_append_digit (n:=158) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 5077)^634=2110 :=
    dense_square_append_digit (n:=317) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 5077)^1269=4219 :=
    dense_square_append_digit (n:=634) (bit:=1) h9 (by decide +kernel)
  exact dense_square_append_digit (n:=1269) (bit:=0) h10 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_2539_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (a3 : ¬3∣a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 2539∈P) : ∃ r∈P, 2539∣r+1 ∧ (r=5077 ∨ 126949≤r) := by
  have nb : ¬2539∣2^a+1 := by
    apply no_seed_of_three_in_order (b:=2) (m:=846) a3
    · change (2:ZMod 2539)^(3*846)=1
      rw [pow_mul',power_2539_2]
      decide +kernel
    · change (2:ZMod 2539)^846≠1
      rw [power_2539_2]
      decide +kernel
  have nf : ¬2539∣1+5^e := by
    intro h
    exact (by decide : ¬8∣2539-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 50, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({17,19,113}:Finset ℕ), 1<d ∧ d<2539*j.val-1 ∧ d∣2539*j.val-1 := by
    decide +kernel
  simpa only [show 2539*2-1=5077 by decide, show 2539*50-1=126949 by decide] using
    five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_5077_needs_large_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 5077∈P) : ∃ r∈P, 5077∣r+1 ∧ 1289557≤r := by
  have nb : ¬5077∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=2538) (power_5077_2.trans (by decide))
      (by decide) odd (by decide)
  have nf : ¬5077∣1+5^e := by
    intro h
    exact (by decide : ¬8∣5077-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 254, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5,7,11,13,31,59,97,149,607}:Finset ℕ), 1<d ∧ d<5077*j.val-1 ∧ d∣5077*j.val-1 := by
    decide +kernel
  obtain ⟨r,hr,div,hit|large⟩ := five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem
    (by decide) (by decide) nb nf table
  · exact (((prime r hr).1.ne_zero) (by simpa using hit)).elim
  · exact ⟨r,hr,div,large⟩

end Erdos1052.ForcedCore
