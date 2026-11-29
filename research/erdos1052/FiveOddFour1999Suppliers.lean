import research.erdos1052.FiveOddFour199399Next

/-! The first two possible simple suppliers of 1999 when 5839 occupies the shift of 73. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 16000 in
theorem five_odd_four_1999_supplier_cases_with_fixed_73 {a e supplier73 : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (four : 4∣e) (p73 : supplier73∈P) (d73 : 73∣supplier73+1)
    (different : supplier73≠291853) (mem : 1999∈P) :
    ∃ r∈P, 1999∣r+1 ∧ (r=15991 ∨ r=39979 ∨ 639679≤r) := by
  have nb : ¬1999∣2^a+1 :=
    odd_binary_blocked_by_period (m:=333) (by decide +kernel) (by decide) (by decide)
  have nf : ¬1999∣1+5^e := by
    intro h
    exact (by decide : ¬8∣1999-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  obtain ⟨r,hr,gt,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have r6 := prime_mod_six_of_no2mod3 rp (lt_trans (by decide) gt) (no2mod3 r hr)
  have sum6 : (r+1)%6=2 := by rw [Nat.add_mod,r6]
  have rem : k%6=2 := calc
    k%6 = ((1999%6)*(k%6))%6 := by rw [show 1999%6=1 by decide,one_mul,Nat.mod_mod]
    _ = (1999*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) gt) shift
  have table : ∀ i : Fin 53, let j := 2+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣j) →
      j=8 ∨ j=20 ∨ j=146 ∨
      ∃ d∈({5,7,17,23,31,47,59,73,127,541}:Finset ℕ), 1<d ∧ d<1999*j-1 ∧ d∣1999*j-1 := by
    decide +kernel
  by_cases small : k<320
  · let i : Fin 53 := ⟨k/6,by omega⟩
    have same : 2+6*i.val=k := by dsimp [i]; omega
    have opts := table i
    simp only [same] at opts
    rcases opts blocked with first|second|collision|⟨d,_,unit,lt,hdiv⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
      have hd : 73∣r+1 := by rw [shift,collision]; decide
      have conflict := unique 73 (by decide) (by decide) (by decide) r hr supplier73 p73 hd d73
      have actual : r=291853 := by omega
      exact (different (conflict.symm.trans actual)).elim
    · have eqr : 1999*k-1=r := by rw [←shift,Nat.add_sub_cancel]
      rw [eqr] at lt hdiv
      rcases (Nat.dvd_prime rp).mp hdiv with one|whole
      · exact (Nat.lt_irrefl 1 (one ▸ unit)).elim
      · exact (Nat.lt_irrefl r (whole ▸ lt)).elim
  · have reach : 320≤k := by omega
    exact Or.inr (Or.inr (Nat.le_of_succ_le_succ
      (by simpa only [←shift] using Nat.mul_le_mul_left 1999 reach)))


theorem five_odd_four_1999_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (four : 4∣e) (p5839 : 5839∈P) (mem : 1999∈P) :
    ∃ r∈P, 1999∣r+1 ∧ (r=15991 ∨ r=39979 ∨ 639679≤r) := by
  exact five_odd_four_1999_supplier_cases_with_fixed_73 prime balance no2mod3 core four p5839
    (by decide) (by decide) mem

set_option maxRecDepth 16000 in
theorem five_odd_four_39979_supplier_floor {r : ℕ} (rp : r.Prime)
    (no2mod3 : r%3≠2) (div : 39979∣r+1) : 319831≤r := by
  have large : 3<r := by
    have lo := Nat.le_of_dvd (by omega : 0<r+1) div
    omega
  obtain ⟨k,shift⟩ := div
  have r6 := prime_mod_six_of_no2mod3 rp large no2mod3
  have sum6 : (r+1)%6=2 := by rw [Nat.add_mod,r6]
  have rem : k%6=2 := calc
    k%6 = ((39979%6)*(k%6))%6 := by rw [show 39979%6=1 by decide,one_mul,Nat.mod_mod]
    _ = (39979*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6
  have klo : 8≤k := by
    by_contra! small
    have two : k=2 := by clear shift; omega
    have eq : r+1=79957+1 := by rw [shift,two]
    exact (by norm_num : ¬Nat.Prime 79957) (Nat.succ.inj eq ▸ rp)
  exact Nat.le_of_succ_le_succ (by simpa only [←shift] using Nat.mul_le_mul_left 39979 klo)

end Erdos1052.ForcedCore
