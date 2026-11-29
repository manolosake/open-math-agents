import research.erdos1052.FiveOddFour5839Next

/-! Simple suppliers of 4999, 5119 and 8191 when the shift of 61 is occupied. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private def extraCofactors : Finset ℕ := {61,109,211,227,379,523}

private theorem extra_cofactor_exclusions {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1))=2^(a+1)*5^e*(∏ q∈P,q))
    (no2mod3 : ∀ q∈P,q%3≠2) (core : oddFourCore⊆P) (p487 : 487∈P) (hp : p∈P) (large : 487<p) :
    ∀ d∈extraCofactors, ¬d∣p+1 := by
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  intro d hd div
  simp only [extraCofactors,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · have eq := unique 61 (by decide) (by decide) (by decide) p hp 487 p487 div (by decide)
    omega
  · have p109 := close 109 (by norm_num) (by decide) (by decide) p hp div
    have p11 := close 11 (by decide) (by decide) (by decide) 109 p109 (by decide)
    exact no2mod3 11 p11 (by decide)
  · have p211 := close 211 (by norm_num) (by decide) (by decide) p hp div
    have p53 := close 53 (by decide) (by decide) (by decide) 211 p211 (by decide)
    exact no2mod3 53 p53 (by decide)
  · have p227 := close 227 (by norm_num) (by decide) (by decide) p hp div
    exact no2mod3 227 p227 (by decide)
  · have p379 := close 379 (by norm_num) (by decide) (by decide) p hp div
    have eq := unique 19 (by decide) (by decide) (by decide) 379 p379 37 (core (by decide))
      (by decide) (by decide)
    omega
  · have p523 := close 523 (by norm_num) (by decide) (by decide) p hp div
    have p131 := close 131 (by norm_num) (by decide) (by decide) 523 p523 (by decide)
    exact no2mod3 131 p131 (by decide)

private theorem no_fifth_seed_for_four {q e : ℕ} (qp : q.Prime) (q2 : q≠2)
    (notEight : ¬8∣q-1) (four : 4∣e) : ¬q∣1+5^e := by
  intro h
  exact notEight (five_power_order_divisor (b:=5) (v:=2) qp q2
    (by simpa only [Nat.add_comm 1 (5^e)] using h) four)

private theorem supplier_floor_with_extra_cofactors {a e q cut : ℕ} {P C : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (p487 : 487∈P) (mem : q∈P)
    (qmin : 487<q) (q6 : q%6=1) (cut6 : cut%6=2)
    (nb : ¬q∣2^a+1) (nf : ¬q∣1+5^e)
    (sparse : ∀ i : Fin (cut/6), let k := 2+6*i.val
      (∀ d∈oddFour997BadCofactors ∪ extraCofactors, ¬d∣k) →
      ∃ d∈C, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) : ∃ r∈P, q∣r+1 ∧ q*cut-1≤r := by
  obtain ⟨r,hr,gt,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rlarge : 487<r := qmin.trans gt
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp (by omega) (no2mod3 r hr) q6 shift
  have base := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr (by omega) shift
  have extra := extra_cofactor_exclusions prime balance no2mod3 core p487 hr rlarge
  have blocked : ∀ d∈oddFour997BadCofactors ∪ extraCofactors, ¬d∣k := by
    intro d hd divides
    rcases Finset.mem_union.mp hd with old|new
    · exact base d old divides
    · exact extra d new (by rw [shift]; exact dvd_mul_of_dvd_right divides q)
  have table : ∀ j : Fin cut, j.val%6=2 → (∀ d∈oddFour997BadCofactors ∪ extraCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈C, 1<d ∧ d<q*j.val-1 ∧ d∣q*j.val-1 := by
    intro j mod excluded
    let i : Fin (cut/6) := ⟨j.val/6,by omega⟩
    have repr : 2+6*i.val=j.val := by dsimp [i]; omega
    exact Or.inr (by simpa only [repr] using sparse i (by simpa only [repr] using excluded))
  have eqr : q*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  rcases certified_cofactor (eqr.symm ▸ rp) k6 blocked table with hit|large
  · omega
  · rw [←eqr]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left q large) 1

set_option maxRecDepth 16000 in
theorem five_odd_four_4999_needs_large_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (four : 4∣e) (p487 : 487∈P)
    (mem : 4999∈P) : ∃ r∈P, 4999∣r+1 ∧ 5408917≤r := by
  have nb : ¬4999∣2^a+1 :=
    five_odd_four_no_binary_seed_of_square_root (m:=2499) (prime _ mem).1 100
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have nf := no_fifth_seed_for_four (prime _ mem).1 (by decide) (by decide) four
  have table : ∀ i : Fin 180, let k := 2+6*i.val
      (∀ d∈oddFour997BadCofactors ∪ extraCofactors, ¬d∣k) →
      ∃ d∈({5,7,11,13,17,19,29,31,37,53,67,89,127,163,223,241,281,347,421,503,661,743,821,829}:Finset ℕ), 1<d ∧ d<4999*k-1 ∧ d∣4999*k-1 := by
    decide +kernel
  simpa only [show 4999*1082-1=5408917 by decide] using
    supplier_floor_with_extra_cofactors (cut:=1082) prime balance no2mod3 core p487 mem
      (by decide) (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_5119_needs_large_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (four : 4∣e) (p487 : 487∈P)
    (mem : 5119∈P) : ∃ r∈P, 5119∣r+1 ∧ 2620927≤r := by
  have nb : ¬5119∣2^a+1 :=
    five_odd_four_no_binary_seed_of_square_root (m:=2559) (prime _ mem).1 295
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have nf := no_fifth_seed_for_four (prime _ mem).1 (by decide) (by decide) four
  have table : ∀ i : Fin 85, let k := 2+6*i.val
      (∀ d∈oddFour997BadCofactors ∪ extraCofactors, ¬d∣k) →
      ∃ d∈({5,7,11,13,17,19,29,31,37,41,47,61,67,311,389}:Finset ℕ), 1<d ∧ d<5119*k-1 ∧ d∣5119*k-1 := by
    decide +kernel
  simpa only [show 5119*512-1=2620927 by decide] using
    supplier_floor_with_extra_cofactors (cut:=512) prime balance no2mod3 core p487 mem
      (by decide) (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_8191_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (four : 4∣e)
    (mem : 8191∈P) : ∃ r∈P, 8191∣r+1 ∧ (r=16381 ∨ 163819≤r) := by
  have nb : ¬8191∣2^a+1 :=
    five_odd_four_no_binary_seed_of_square_root (m:=4095) (prime _ mem).1 128
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  have nf := no_fifth_seed_for_four (prime _ mem).1 (by decide) (by decide) four
  have table : ∀ j : Fin 20, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({7}:Finset ℕ), 1<d ∧ d<8191*j.val-1 ∧ d∣8191*j.val-1 := by
    decide +kernel
  simpa only [show 8191*2-1=16381 by decide, show 8191*20-1=163819 by decide] using
    five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

end Erdos1052.ForcedCore
