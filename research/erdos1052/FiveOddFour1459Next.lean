import research.erdos1052.FiveOddFour5839Next
import research.erdos1052.FiveTerminalSeededSupplier
import research.erdos1052.FiveDenseSmallSupport

/-! The first two links in the branch where 1459 supplies 73. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)

private theorem power_1459_2 : (2:ZMod 1459)^162=339 := by
  have h0 : (2:ZMod 1459)^1=2 := by simp
  have h1 : (2:ZMod 1459)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 1459)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 1459)^10=1024 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 1459)^20=1014 :=
    dense_square_append_digit (n:=10) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 1459)^40=1060 :=
    dense_square_append_digit (n:=20) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 1459)^81=340 :=
    dense_square_append_digit (n:=40) (bit:=1) h5 (by decide +kernel)
  exact dense_square_append_digit (n:=81) (bit:=0) h6 (by decide +kernel)

private theorem power_2917_2 : (2:ZMod 2917)^486=2916 := by
  have h0 : (2:ZMod 2917)^1=2 := by simp
  have h1 : (2:ZMod 2917)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 2917)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 2917)^15=681 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 2917)^30=2875 :=
    dense_square_append_digit (n:=15) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 2917)^60=1764 :=
    dense_square_append_digit (n:=30) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 2917)^121=1431 :=
    dense_square_append_digit (n:=60) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 2917)^243=54 :=
    dense_square_append_digit (n:=121) (bit:=1) h6 (by decide +kernel)
  exact dense_square_append_digit (n:=243) (bit:=0) h7 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_1459_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (a3 : ¬3∣a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 1459∈P) : ∃ r∈P, 1459∣r+1 ∧ (r=2917 ∨ 29179≤r) := by
  have nb : ¬1459∣2^a+1 := by
    apply no_seed_of_three_in_order (b:=2) (m:=162) a3
    · change (2:ZMod 1459)^(3*162)=1
      rw [pow_mul',power_1459_2]
      decide +kernel
    · change (2:ZMod 1459)^162≠1
      rw [power_1459_2]
      decide +kernel
  have nf : ¬1459∣1+5^e := by
    intro h
    exact (by decide : ¬8∣1459-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 20, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({11}:Finset ℕ), 1<d ∧ d<1459*j.val-1 ∧ d∣1459*j.val-1 := by
    decide +kernel
  simpa only [show 1459*2-1=2917 by decide, show 1459*20-1=29179 by decide] using
    five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_2917_needs_large_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 2917∈P) : ∃ r∈P, 2917∣r+1 ∧ 1791037≤r := by
  have nb : ¬2917∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=486) (power_2917_2.trans (by decide))
      (by decide) odd (by decide)
  have nf : ¬2917∣1+5^e := by
    intro h
    exact (by decide : ¬8∣2917-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  let factors : Finset ℕ := {5,7,11,13,19,23,79,83,131,197,227,239,269}
  have sparse : ∀ i : Fin 102, let k := 2+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣k) → ∃ d∈factors, 1<d ∧ d<2917*k-1 ∧ d∣2917*k-1 := by
    decide +kernel
  have table : ∀ j : Fin 614, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈factors, 1<d ∧ d<2917*j.val-1 ∧ d∣2917*j.val-1 := by
    intro j mod excluded
    let i : Fin 102 := ⟨j.val/6,by omega⟩
    have repr : 2+6*i.val=j.val := by dsimp [i]; omega
    exact Or.inr (by simpa only [repr] using sparse i (by simpa only [repr] using excluded))
  obtain ⟨r,hr,div,hit|large⟩ := five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem
    (by decide) (by decide) nb nf table
  · exact (((prime r hr).1.ne_zero) (by simpa using hit)).elim
  · exact ⟨r,hr,div,large⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_1459_large_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 1459∣r+1) (lo : 29179≤r) : r=29179 ∨ 46687≤r := by
  obtain ⟨k,shift⟩ := div
  have mod6 := cofactor_mod_six (prime r hr).1 (by omega) (no2mod3 r hr) (by decide) shift
  by_cases small : k<32
  · have cases : k=20 ∨ k=26 := by omega
    rcases cases with first | second
    · exact Or.inl (by omega)
    · have excluded := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr (by omega) shift
      have d13 : 13∣k := by rw [second]; decide
      exact (excluded 13 (by decide +kernel) d13).elim
  · exact Or.inr (by omega)

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 29179∣r+1) : 4260133≤r := by
  have table : ∀ j : Fin 146, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({11,13,23,29,31,61,353}:Finset ℕ), 1<d ∧ d<29179*j.val-1 ∧ d∣29179*j.val-1 := by
    decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr
    (by decide) (by decide) div table with hit|large
  · exact (((prime r hr).1.ne_zero) (by simpa using hit)).elim
  · exact large

end Erdos1052.ForcedCore
