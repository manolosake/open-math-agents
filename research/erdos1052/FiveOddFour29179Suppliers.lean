import research.erdos1052.FiveOddFourDeepChainSuppliers
import research.erdos1052.FiveOddFour1459Next
import research.erdos1052.FiveDenseSmallSupport

/-! Seed obstructions and ordinary supplier bounds for 29179. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem binaryPower29179 : (2:ZMod 29179)^1621=-1 := by
  have step1 : (2:ZMod 29179)^1=2 := by simp
  have step3 : (2:ZMod 29179)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) step1 (by decide +kernel)
  have step6 : (2:ZMod 29179)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) step3 (by decide +kernel)
  have step12 : (2:ZMod 29179)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) step6 (by decide +kernel)
  have step25 : (2:ZMod 29179)^25=27761 :=
    dense_square_append_digit (n:=12) (bit:=1) step12 (by decide +kernel)
  have step50 : (2:ZMod 29179)^50=26552 :=
    dense_square_append_digit (n:=25) (bit:=0) step25 (by decide +kernel)
  have step101 : (2:ZMod 29179)^101=591 :=
    dense_square_append_digit (n:=50) (bit:=1) step50 (by decide +kernel)
  have step202 : (2:ZMod 29179)^202=28312 :=
    dense_square_append_digit (n:=101) (bit:=0) step101 (by decide +kernel)
  have step405 : (2:ZMod 29179)^405=15249 :=
    dense_square_append_digit (n:=202) (bit:=1) step202 (by decide +kernel)
  have step810 : (2:ZMod 29179)^810=4550 :=
    dense_square_append_digit (n:=405) (bit:=0) step405 (by decide +kernel)
  have step1621 : (2:ZMod 29179)^1621=29178 :=
    dense_square_append_digit (n:=810) (bit:=1) step810 (by decide +kernel)
  exact step1621.trans (by decide +kernel)

private theorem binaryPower2995609 : (2:ZMod 2995609)^1621=-1 := by
  have step1 : (2:ZMod 2995609)^1=2 := by simp
  have step3 : (2:ZMod 2995609)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) step1 (by decide +kernel)
  have step6 : (2:ZMod 2995609)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) step3 (by decide +kernel)
  have step12 : (2:ZMod 2995609)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) step6 (by decide +kernel)
  have step25 : (2:ZMod 2995609)^25=602733 :=
    dense_square_append_digit (n:=12) (bit:=1) step12 (by decide +kernel)
  have step50 : (2:ZMod 2995609)^50=579032 :=
    dense_square_append_digit (n:=25) (bit:=0) step25 (by decide +kernel)
  have step101 : (2:ZMod 2995609)^101=1021834 :=
    dense_square_append_digit (n:=50) (bit:=1) step50 (by decide +kernel)
  have step202 : (2:ZMod 2995609)^202=1241734 :=
    dense_square_append_digit (n:=101) (bit:=0) step101 (by decide +kernel)
  have step405 : (2:ZMod 2995609)^405=933334 :=
    dense_square_append_digit (n:=202) (bit:=1) step202 (by decide +kernel)
  have step810 : (2:ZMod 2995609)^810=1240792 :=
    dense_square_append_digit (n:=405) (bit:=0) step405 (by decide +kernel)
  have step1621 : (2:ZMod 2995609)^1621=2995608 :=
    dense_square_append_digit (n:=810) (bit:=1) step810 (by decide +kernel)
  exact step1621.trans (by decide +kernel)

private theorem binarySquareOrder29179 : orderOf ((2:ZMod 29179)^2)=1621 := by
  have : Fact (Nat.Prime 1621) := ⟨by norm_num⟩
  have period : ((2:ZMod 29179)^2)^1621=1 := by
    rw [←pow_mul,Nat.mul_comm 2 1621,pow_mul,binaryPower29179]
    norm_num
  simpa using (orderOf_eq_prime_pow (p:=1621) (n:=0) (x:=(2:ZMod 29179)^2)
    (by decide +kernel) (by simpa using period))

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_is_not_binary_seed {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) : ¬29179∣2^a+1 := by
  intro seed
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) 29179).mpr seed
  push_cast at z
  have neg : (2:ZMod 29179)^a=-1 := by linear_combination z
  have square : ((2:ZMod 29179)^2)^a=1 := by
    rw [←pow_mul,Nat.mul_comm 2 a,pow_mul,neg]
    norm_num
  have index := orderOf_dvd_iff_pow_eq_one.mpr square
  rw [binarySquareOrder29179] at index
  obtain ⟨m,hm⟩ := index
  have hmOdd : Odd m := Nat.odd_iff.mpr (by
    have ha := Nat.odd_iff.mp odd
    omega)
  have otherSeed : 2995609∣2^a+1 := by
    apply (ZMod.natCast_eq_zero_iff (2^a+1) 2995609).mp
    push_cast
    rw [hm,pow_mul,binaryPower2995609,hmOdd.neg_one_pow]
    exact neg_add_cancel 1
  have primeOther : Nat.Prime 2995609 := by norm_num
  have whole : 2995609∣2^(a+1)*5^e*(∏ p∈P,p) := by
    rw [←balance]
    exact (otherSeed.mul_right _).mul_right _
  have inProduct : 2995609∣∏ p∈P,p := by
    rcases primeOther.dvd_mul.mp whole with base|prod
    · rcases primeOther.dvd_mul.mp base with two|five
      · exact ((by decide : ¬2995609∣2) (primeOther.dvd_of_dvd_pow two)).elim
      · exact ((by decide : ¬2995609∣5) (primeOther.dvd_of_dvd_pow five)).elim
    · exact prod
  obtain ⟨p,hp,div⟩ := (Prime.dvd_finsetProd_iff primeOther.prime _).mp inProduct
  have eq := (Nat.prime_dvd_prime_iff_eq primeOther (prime p hp).1).mp div
  have p2995609 : 2995609∈P := eq.symm ▸ hp
  obtain ⟨close,_,_,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have p647 := close 647 (by norm_num) (by decide) (by decide) 2995609 p2995609 (by decide)
  exact no2mod3 647 p647 (by decide)

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_supplier_floor_after_1459 {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (p1459 : 1459∈P)
    (hr : r∈P) (div : 29179∣r+1) : 14939647≤r := by
  have floor := five_odd_four_29179_supplier_floor prime balance no2mod3 core hr div
  have firstTable : ∀ j : Fin 422, j.val%6=2 → 146≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=146 ∨ ∃ d∈({5,7,11,61,461,971}:Finset ℕ),
        1<d ∧ d<29179*j.val-1 ∧ d∣29179*j.val-1 := by decide +kernel
  have secondTable : ∀ j : Fin 512, j.val%6=2 → 422≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=422 ∨ ∃ d∈({5,7,11,31,61,97,461,971}:Finset ℕ),
        1<d ∧ d<29179*j.val-1 ∧ d∣29179*j.val-1 := by decide +kernel
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  rcases five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div floor firstTable with rfl|above
  · have impossible := unique 73 (by decide) (by decide) (by decide)
      4260133 hr 1459 p1459 (by decide) (by decide)
    omega
  · rcases five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
      (by omega) (by decide) (by decide) div above secondTable with rfl|large
    · have p211 := close 211 (by norm_num) (by decide) (by decide) 12313537 hr (by decide)
      have p53 := close 53 (by decide) (by decide) (by decide) 211 p211 (by decide)
      exact (no2mod3 53 p53 (by decide)).elim
    · exact large

theorem five_odd_four_29179_needs_supplier_after_1459 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (p1459 : 1459∈P) (present : 29179∈P) :
    ∃ r∈P, 29179∣r+1 ∧ 14939647≤r := by
  have noBinary := five_odd_four_29179_is_not_binary_seed prime balance odd no2mod3
  have noFive : ¬29179∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣29179-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ present).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  obtain ⟨r,hr,_,div⟩ := five_simple_supplier_from_seed_exclusion prime balance present noBinary noFive
  exact ⟨r,hr,div,five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hr div⟩


set_option maxRecDepth 16000 in
theorem five_odd_four_29179_next_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P) (div : 29179∣r+1)
    (lower : 14939647≤r) : r=14939647 ∨ 22117681≤r := by
  have table : ∀ j : Fin 758, j.val%6=2 → 512≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=512 ∨ ∃ d∈({5,7,13,17,47,773,3847}:Finset ℕ),
        1<d ∧ d<29179*j.val-1 ∧ d∣29179*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lower table

theorem five_odd_four_14939647_needs_large_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (present : 14939647∈P) :
    ∃ r∈P, 14939647∣r+1 ∧ 746982349≤r := by
  have noBinary : ¬14939647∣2^a+1 :=
    five_odd_four_no_binary_seed_of_square_root (m:=7469823) (prime _ present).1 4428472
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have noFive : ¬14939647∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣14939647-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ present).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  have table : ∀ j : Fin 50, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5,7,43,313}:Finset ℕ),
        1<d ∧ d<14939647*j.val-1 ∧ d∣14939647*j.val-1 := by decide +kernel
  obtain ⟨r,hr,div,cases⟩ := five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core
    present (by decide) (by decide) noBinary noFive table
  exact ⟨r,hr,div,cases.resolve_left (fun zero => (prime r hr).1.ne_zero (by simpa using zero))⟩

end Erdos1052.ForcedCore
