import research.erdos1052.FiveOddFourDeepChainSuppliers
import research.erdos1052.FiveOddFour31981Suppliers

/-! Cofactor bounds that sharpen the charges of 8191, 5119 and 4999. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem supplier_floor_from_composites {a e q r cutoff : ℕ} {P C : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (qmin : 313<q) (q6 : q%6=1) (div : q∣r+1)
    (table : ∀ j : Fin cutoff, j.val%6=2 →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      ∃ d∈C, 1<d ∧ d<q*j.val-1 ∧ d∣q*j.val-1) :
    q*cutoff-1≤r := by
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr qmin q6 div
    (first:=0) (fun j mod blocked => Or.inr (table j mod blocked)) with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

set_option maxRecDepth 16000 in
theorem five_odd_four_8191_after_163819_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (div : 8191∣r+1) (lower : 262111≤r) : r=262111 ∨ 1048447≤r := by
  have table : ∀ j : Fin 128, j.val%6=2 → 32≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=32 ∨ ∃ d∈({7,181,241}:Finset ℕ),
        1<d ∧ d<8191*j.val-1 ∧ d∣8191*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lower table

set_option maxRecDepth 16000 in
theorem five_odd_four_5119_after_2620927_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (div : 5119∣r+1) (lower : 2620927≤r) : r=2620927 ∨ 3204493≤r := by
  have table : ∀ j : Fin 626, j.val%6=2 → 512≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=512 ∨ ∃ d∈({5,7,11,13,29,31}:Finset ℕ),
        1<d ∧ d<5119*j.val-1 ∧ d∣5119*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lower table

set_option maxRecDepth 16000 in
theorem five_odd_four_5119_after_3204493_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (div : 5119∣r+1) (lower : 3204493≤r) : r=3204493 ∨ 4095199≤r := by
  have table : ∀ j : Fin 800, j.val%6=2 → 626≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=626 ∨ ∃ d∈({5,7,11,13,29,31}:Finset ℕ),
        1<d ∧ d<5119*j.val-1 ∧ d∣5119*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lower table

set_option maxRecDepth 16000 in
theorem five_odd_four_4999_after_5408917_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (div : 4999∣r+1) (lower : 5408917≤r) : r=5408917 ∨ 6008797≤r := by
  have table : ∀ j : Fin 1202, j.val%6=2 → 1082≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=1082 ∨ ∃ d∈({5,7,13,19}:Finset ℕ),
        1<d ∧ d<4999*j.val-1 ∧ d∣4999*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lower table

set_option maxRecDepth 16000 in
theorem five_odd_four_262111_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (div : 262111∣r+1) : r=524221 ∨ 13105549≤r := by
  have table : ∀ j : Fin 50, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({13,41,137}:Finset ℕ),
        1<d ∧ d<262111*j.val-1 ∧ d∣262111*j.val-1 := by decide +kernel
  exact five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr
    (by decide) (by decide) div table

theorem five_odd_four_524221_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (div : 524221∣r+1) : 16775071≤r := by
  refine supplier_floor_from_composites (cutoff:=32) (C:={11,17,41})
    prime balance no2mod3 core hr (by decide) (by decide) div ?_
  decide +kernel

theorem five_odd_four_2620927_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (div : 2620927∣r+1) : 20967415≤r := by
  refine supplier_floor_from_composites (cutoff:=8) (C:={19})
    prime balance no2mod3 core hr (by decide) (by decide) div ?_
  decide +kernel

theorem five_odd_four_5408917_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (div : 5408917∣r+1) : 108178339≤r := by
  refine supplier_floor_from_composites (cutoff:=20) (C:={5,13})
    prime balance no2mod3 core hr (by decide) (by decide) div ?_
  decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_127849_supplier_floor_after_487 {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (known : 487∈P) (div : 127849∣r+1) : 40911679≤r := by
  have lower := five_odd_four_127849_supplier_floor prime balance no2mod3 core hr div
  have table : ∀ j : Fin 320, j.val%6=2 → 122≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=122 ∨ ∃ d∈({5,7,11,29,73,83,127}:Finset ℕ),
        1<d ∧ d<127849*j.val-1 ∧ d∣127849*j.val-1 := by decide +kernel
  rcases five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lower table with rfl|large
  · obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    have impossible := unique 61 (by decide) (by decide) (by decide)
      15597577 hr 487 known (by decide) (by decide)
    omega
  · exact large

set_option maxRecDepth 16000 in
theorem five_odd_four_255847_supplier_floor_after_823 {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (known : 823∈P) (div : 255847∣r+1) : 92616613≤r := by
  have lower := five_odd_four_255847_supplier_floor prime balance no2mod3 core hr div
  have table : ∀ j : Fin 362, j.val%6=2 → 206≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=206 ∨ ∃ d∈({5,7,47}:Finset ℕ),
        1<d ∧ d<255847*j.val-1 ∧ d∣255847*j.val-1 := by decide +kernel
  rcases five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lower table with rfl|large
  · obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    have impossible := unique 103 (by decide) (by decide) (by decide)
      52704481 hr 823 known (by decide) (by decide)
    omega
  · exact large

end Erdos1052.ForcedCore
