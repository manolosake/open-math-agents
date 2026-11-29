import research.erdos1052.FiveOddFour1249Next
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Supplier cases for 1249 when 5839 supplies 73. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem cofactor_mod_six {r q k : ℕ} (pr : r.Prime) (size : 3<r) (no2 : r%3≠2)
    (q6 : q%6=1) (shift : r+1=q*k) : k%6=2 := by
  have r6 := prime_mod_six_of_no2mod3 pr size no2
  have sum6 : (r+1)%6=2 := by rw [Nat.add_mod,r6]
  calc
    k%6 = ((q%6)*(k%6))%6 := by rw [q6,one_mul,Nat.mod_mod]
    _ = (q*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6

set_option maxRecDepth 16000 in
theorem five_odd_four_1249_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (p487 : 487∈P) (p5839 : 5839∈P)
    (hr : r∈P) (supplies : 1249∣r+1) (lower : 24979≤r) :
    r=24979 ∨ r=159871 ∨ 257293≤r := by
  obtain ⟨k,shift⟩ := supplies
  have rp := (prime r hr).1
  have rem := cofactor_mod_six rp (lt_of_lt_of_le (by decide) lower) (no2mod3 r hr) (by decide) shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr (by omega) shift
  have table : ∀ i : Fin 31, let j := 20+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣j) →
      j=20 ∨ j=122 ∨ j=128 ∨ j=146 ∨
      ∃ d∈({11,17,163,197}:Finset ℕ), 1<d ∧ d<1249*j-1 ∧ d∣1249*j-1 := by
    decide +kernel
  by_cases small : k<206
  · let i : Fin 31 := ⟨(k-20)/6,by omega⟩
    have eq : 20+6*i.val=k := by dsimp [i]; omega
    have opts := table i
    simp only [eq] at opts
    obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    rcases opts blocked with first|collision61|second|collision73|⟨d,_,unit,lt,hdiv⟩
    · exact Or.inl (by omega)
    · have hd : 61∣r+1 := by rw [shift,collision61]; decide
      have same := unique 61 (by decide) (by decide) (by decide) r hr 487 p487 hd (by decide)
      omega
    · exact Or.inr (Or.inl (by omega))
    · have hd : 73∣r+1 := by rw [shift,collision73]; decide
      have same := unique 73 (by decide) (by decide) (by decide) r hr 5839 p5839 hd (by decide)
      omega
    · have eqr : 1249*k-1=r := by omega
      rw [eqr] at lt hdiv
      rcases (Nat.dvd_prime rp).mp hdiv with one|whole
      · exact (Nat.lt_irrefl 1 (one ▸ unit)).elim
      · exact (Nat.lt_irrefl r (whole ▸ lt)).elim
  · exact Or.inr (Or.inr (by omega))

private theorem binary_period_159871 (prime : Nat.Prime 159871) :
    (2 : ZMod 159871)^79935 = 1 := by
  let primeFact : Fact (Nat.Prime 159871) := ⟨prime⟩
  calc
    _ = ((@legendreSym 159871 primeFact 2 : ℤ) : ZMod 159871) :=
      (@legendreSym.eq_pow 159871 primeFact (2:ℤ)).symm
    _ = 1 := by
      rw [@legendreSym.at_two 159871 primeFact (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      change ((1:ℤ) : ZMod 159871)=1
      norm_num

set_option maxRecDepth 16000 in
theorem five_odd_four_159871_needs_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (four : 4∣e) (mem : 159871∈P) :
    ∃ r∈P, 159871∣r+1 ∧ 3197419≤r := by
  have nb : ¬159871∣2^a+1 :=
    odd_binary_blocked_by_period (m:=79935) (binary_period_159871 (prime _ mem).1)
      (by decide) (by decide)
  have nf : ¬159871∣1+5^e := by
    intro h
    exact (by decide : ¬8∣159871-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  obtain ⟨r,hr,greater,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp (lt_trans (by decide) greater) (no2mod3 r hr) (by decide) shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) greater) shift
  have reach : 20≤k := by
    by_contra! small
    have opts : k=2 ∨ k=8 ∨ k=14 := by clear shift; omega
    rcases opts with rfl|rfl|rfl
    · have eq : r+1=319741+1 := shift
      exact (by norm_num : ¬Nat.Prime 319741) (Nat.succ.inj eq ▸ rp)
    · have eq : r+1=1278967+1 := shift
      exact (by norm_num : ¬Nat.Prime 1278967) (Nat.succ.inj eq ▸ rp)
    · exact blocked 7 (by decide) (by decide)
  exact Nat.le_of_succ_le_succ (by simpa only [←shift] using Nat.mul_le_mul_left 159871 reach)

end Erdos1052.ForcedCore
