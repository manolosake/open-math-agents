import research.erdos1052.FiveOddFour5839Next
import research.erdos1052.FiveDenseNamedSuppliers

/-! Ordinary supplier cases for three more roots in the odd-four branch. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_no_seed_period)

private theorem supplier_from_two_square_roots {a e p m first cutoff : ℕ} {P C : Finset ℕ}
    (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1))=2^(a+1)*5^e*(∏ q∈P,q))
    (no2mod3 : ∀ q∈P,q%3≠2) (core : oddFourCore⊆P) (mem : p∈P)
    (pmin : 313<p) (p6 : p%6=1) (x y : ZMod p)
    (square2 : x^2=2) (square5 : y^2=5) (nonzero2 : x≠0) (nonzero5 : y≠0)
    (half : 2*m=p-1) (odd : Odd m) (distinct : (1:ZMod p)≠ -1)
    (table : ∀ j : Fin cutoff, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
        j.val=first ∨ ∃ d∈C, 1<d ∧ d<p*j.val-1 ∧ d∣p*j.val-1) :
    ∃ r∈P, p∣r+1 ∧ (r=p*first-1 ∨ p*cutoff-1≤r) := by
  have pp := (prime p mem).1
  have noBinary : ¬p∣2^a+1 :=
    five_odd_four_no_binary_seed_of_square_root pp x square2 nonzero2 half odd distinct.symm
  have period : (5:ZMod p)^(1*m)=1 := by
    rw [one_mul,←square5,←pow_mul,half]
    exact @ZMod.pow_card_sub_one_eq_one p ⟨pp⟩ y nonzero5
  have noFive : ¬p∣1+5^e := dense_no_seed_period odd period (one_dvd e) distinct
  exact five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem pmin p6
    noBinary noFive table

set_option maxRecDepth 16000 in
theorem five_odd_four_49999_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (mem : 49999∈P) :
    ∃ r∈P, 49999∣r+1 ∧ (r=999979 ∨ 2499949≤r) := by
  have table : ∀ j : Fin 50, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=20 ∨ ∃ d∈({19,53,113}:Finset ℕ),
        1<d ∧ d<49999*j.val-1 ∧ d∣49999*j.val-1 := by decide +kernel
  exact supplier_from_two_square_roots (m:=24999) prime balance no2mod3 core mem
    (by decide) (by decide) 13420 500 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) table

set_option maxRecDepth 16000 in
theorem five_odd_four_79999_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (mem : 79999∈P) :
    ∃ r∈P, 79999∣r+1 ∧ (r=3999949 ∨ 9759877≤r) := by
  have table : ∀ j : Fin 122, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=50 ∨ ∃ d∈({11,31,193,631,919}:Finset ℕ),
        1<d ∧ d<79999*j.val-1 ∧ d∣79999*j.val-1 := by decide +kernel
  exact supplier_from_two_square_roots (m:=39999) prime balance no2mod3 core mem
    (by decide) (by decide) 400 34466 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) table

set_option maxRecDepth 16000 in
theorem five_odd_four_81919_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (mem : 81919∈P) :
    ∃ r∈P, 81919∣r+1 ∧ (r=655351 ∨ 11960173≤r) := by
  have table : ∀ j : Fin 146, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=8 ∨ ∃ d∈({7,11,13,19,109,127}:Finset ℕ),
        1<d ∧ d<81919*j.val-1 ∧ d∣81919*j.val-1 := by decide +kernel
  exact supplier_from_two_square_roots (m:=40959) prime balance no2mod3 core mem
    (by decide) (by decide) 43671 640 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) table

end Erdos1052.ForcedCore
