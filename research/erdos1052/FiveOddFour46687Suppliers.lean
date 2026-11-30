import research.erdos1052.FiveOddFourDeepChainSuppliers
import research.erdos1052.FiveDenseSmallSupport

/-! Cofactor restrictions on the simple supplier of 46687. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 16000 in
theorem five_odd_four_46687_refined_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (p487 : 487∈P) (p1459 : 1459∈P) (hr : r∈P) (div : 46687∣r+1) :
    r=933739 ∨ 14939839≤r := by
  have lo := Nat.le_of_dvd (by omega : 0<r+1) div
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp (by omega) (no2mod3 r hr) (by decide) shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr (by omega) shift
  have form : 46687*k-1=r := by omega
  have table : ∀ j : Fin 320, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=20 ∨ j.val=122 ∨ j.val=146 ∨ ∃ d∈({5,7,31,37,47,59,367}:Finset ℕ),
        1<d ∧ d<46687*j.val-1 ∧ d∣46687*j.val-1 := by decide +kernel
  by_cases below : k<320
  · obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    rcases table ⟨k,below⟩ k6 blocked with first|collision61|collision73|⟨d,_,unit,lt,dd⟩
    · change k=20 at first
      exact Or.inl (by omega)
    · change k=122 at collision61
      have hd : 61∣r+1 := by rw [shift,collision61]; decide
      have eq := unique 61 (by decide) (by decide) (by decide) r hr 487 p487 hd (by decide)
      omega
    · change k=146 at collision73
      have hd : 73∣r+1 := by rw [shift,collision73]; decide
      have eq := unique 73 (by decide) (by decide) (by decide) r hr 1459 p1459 hd (by decide)
      omega
    · change d<46687*k-1 at lt
      change d∣46687*k-1 at dd
      rw [form] at lt dd
      rcases (Nat.dvd_prime rp).mp dd with one|whole
      · exact (Nat.lt_irrefl 1 (one ▸ unit)).elim
      · exact (Nat.lt_irrefl r (whole ▸ lt)).elim
  · exact Or.inr (by omega)

private theorem binary_power_933739 : (2:ZMod 933739)^311246=128583 := by
  have step1 : (2:ZMod 933739)^1=2 := by simp
  have step2 : (2:ZMod 933739)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) step1 (by decide +kernel)
  have step4 : (2:ZMod 933739)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) step2 (by decide +kernel)
  have step9 : (2:ZMod 933739)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) step4 (by decide +kernel)
  have step18 : (2:ZMod 933739)^18=262144 :=
    dense_square_append_digit (n:=9) (bit:=0) step9 (by decide +kernel)
  have step37 : (2:ZMod 933739)^37=42584 :=
    dense_square_append_digit (n:=18) (bit:=1) step18 (by decide +kernel)
  have step75 : (2:ZMod 933739)^75=151836 :=
    dense_square_append_digit (n:=37) (bit:=1) step37 (by decide +kernel)
  have step151 : (2:ZMod 933739)^151=309972 :=
    dense_square_append_digit (n:=75) (bit:=1) step75 (by decide +kernel)
  have step303 : (2:ZMod 933739)^303=861629 :=
    dense_square_append_digit (n:=151) (bit:=1) step151 (by decide +kernel)
  have step607 : (2:ZMod 933739)^607=652957 :=
    dense_square_append_digit (n:=303) (bit:=1) step303 (by decide +kernel)
  have step1215 : (2:ZMod 933739)^1215=293074 :=
    dense_square_append_digit (n:=607) (bit:=1) step607 (by decide +kernel)
  have step2431 : (2:ZMod 933739)^2431=106427 :=
    dense_square_append_digit (n:=1215) (bit:=1) step1215 (by decide +kernel)
  have step4863 : (2:ZMod 933739)^4863=904518 :=
    dense_square_append_digit (n:=2431) (bit:=1) step2431 (by decide +kernel)
  have step9726 : (2:ZMod 933739)^9726=429395 :=
    dense_square_append_digit (n:=4863) (bit:=0) step4863 (by decide +kernel)
  have step19452 : (2:ZMod 933739)^19452=228129 :=
    dense_square_append_digit (n:=9726) (bit:=0) step9726 (by decide +kernel)
  have step38905 : (2:ZMod 933739)^38905=861213 :=
    dense_square_append_digit (n:=19452) (bit:=1) step19452 (by decide +kernel)
  have step77811 : (2:ZMod 933739)^77811=537778 :=
    dense_square_append_digit (n:=38905) (bit:=1) step38905 (by decide +kernel)
  have step155623 : (2:ZMod 933739)^155623=128584 :=
    dense_square_append_digit (n:=77811) (bit:=1) step77811 (by decide +kernel)
  exact dense_square_append_digit (n:=155623) (bit:=0) step155623 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_933739_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (a3 : ¬3∣a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 933739∈P) : ∃ r∈P, 933739∣r+1 ∧ (r=1867477 ∨ 7469911≤r) := by
  have nb : ¬933739∣2^a+1 := by
    apply no_seed_of_three_in_order (b:=2) (m:=311246) a3
    · change (2:ZMod 933739)^(3*311246)=1
      rw [pow_mul',binary_power_933739]
      decide +kernel
    · change (2:ZMod 933739)^311246≠1
      rw [binary_power_933739]
      decide +kernel
  have nf : ¬933739∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣933739-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  have table : ∀ j : Fin 8, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈(∅:Finset ℕ), 1<d ∧ d<933739*j.val-1 ∧ d∣933739*j.val-1 := by decide +kernel
  exact five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem
    (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_1867477_supplier_options {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 1867477∣r+1) : r=3734953 ∨ 474339157≤r := by
  have table : ∀ j : Fin 254, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({5,11,17,23,41,53,97,461,2971}:Finset ℕ),
        1<d ∧ d<1867477*j.val-1 ∧ d∣1867477*j.val-1 := by decide +kernel
  exact five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide) div table

theorem five_odd_four_3734953_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 3734953∣r+1) : 29879623≤r := by
  have table : ∀ j : Fin 8, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5}:Finset ℕ), 1<d ∧ d<3734953*j.val-1 ∧ d∣3734953*j.val-1 := by decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide)
    div table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

end Erdos1052.ForcedCore
