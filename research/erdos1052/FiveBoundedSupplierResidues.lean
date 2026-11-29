import research.erdos1052.FiveTerminalSeedClasses
import research.erdos1052.FiveOddDeepShifts
import research.erdos1052.FiveLowFortyOne
import research.erdos1052.FiveSupplierFortyOne

/-! Seed residues when there is a unique simple supplier of 3. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_seed_mod_twenty_four {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (positive : 0<e) (four : 4∣e) (only : ∀ p∈P, 3∣p+1 → p=q) :
    ∀ r, r.Prime → r≠2 → r∣1+5^e → r%24=1 := by
  intro r rp r2 div
  have r3 := five_even_seed_mod_three prime balance positive (Nat.even_iff.mpr (by omega)) only rp r2 div
  have power := five_power_order_divisor (b:=5) (v:=2) rp r2
    (by simpa only [Nat.add_comm 1 (5^e)] using div) four
  change 8∣r-1 at power
  have r8 : r%8=1 := by have := rp.two_le; omega
  omega

theorem five_seed_mod_three_eighty_four {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (positive : 0<e) (large : 64∣e) (only : ∀ p∈P, 3∣p+1 → p=q) :
    ∀ r, r.Prime → r≠2 → r∣1+5^e → r%384=1 := by
  intro r rp r2 div
  have r3 := five_even_seed_mod_three prime balance positive (Nat.even_iff.mpr (by omega)) only rp r2 div
  have power := five_power_order_divisor (b:=5) (v:=6) rp r2
    (by simpa only [Nat.add_comm 1 (5^e)] using div) large
  change 128∣r-1 at power
  have r128 : r%128=1 := by have := rp.two_le; omega
  omega

set_option maxRecDepth 12000 in
theorem five_nine_divides_binary_supplier_eleven {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (nine : 9∣a) (only : ∀ p∈P, 3∣p+1 → p=q) : q=11 := by
  have order : a%36=18 := by omega
  have seed109 : 109∣2^a+1 := by
    have div := (by decide : 109∣1+2^18).trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=18) order)
    simpa only [Nat.add_comm 1 (2^a)] using div
  obtain ⟨close,fromTwo,_,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have mem109 := fromTwo 109 (by decide) (by decide) (by decide) seed109
  have mem11 := close 11 (by decide) (by decide) (by decide) 109 mem109 (by decide)
  exact (only 11 mem11 (by decide)).symm


set_option maxRecDepth 12000 in
theorem five_low_suppliers_are_distinct {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (amin : 20≤a) (emin : 41≤e) (four : 4∣e)
    (mem : q∈P) (sourceThree : 3∣q+1) (only : ∀ p∈P, 3∣p+1 → p=q) :
    (¬7∣q+1) ∧ q≠41 ∧ (¬5∣a) ∧ (¬q∣2^a+1) ∧ (∃ p∈P, q∣p+1) ∧
    (∀ r, r.Prime → r∣2^a+1 → r=5 ∨ r%12=1) ∧
    (∀ r, r.Prime → r≠2 → r∣1+5^e → r%24=1) := by
  have distinct : ¬7∣q+1 := by
    intro sourceSeven
    have even : 2∣q+1 := by
      have odd := Nat.odd_iff.mp ((prime q mem).1.odd_of_ne_two (prime q mem).2)
      omega
    have six : 6∣q+1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) even sourceThree
    have multiple : 42∣q+1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 6 7) six sourceSeven
    obtain ⟨k,eq⟩ := multiple
    have size : q=41 ∨ 83≤q := by omega
    have onlySeven (p : ℕ) (hp : p∈P) (h : 7∣p+1) : p=q :=
      (facts prime (hK5 e) balance).2.2.1 7 (by decide) (by decide) (by decide) p hp q mem h sourceSeven
    have bound := Erdos1052.SupplierFortyOne.five_shared_three_and_seven_a_bound prime balance emin sourceThree
      only onlySeven size
    omega
  have not41 : q≠41 := fun h => distinct (h.symm ▸ (by decide : 7∣41+1))
  have seed5 := five_seed_mod_twenty_four prime balance (by omega) four only
  have source := five_low_forty_one prime five_absent balance low mem (by omega) only seed5
  have noFive : ¬5∣a := fun h => not41 (source.1 h).1
  obtain ⟨noTwo,supplier⟩ := source.2 noFive
  have classes := five_low_binary_prime_classes prime five_absent balance low mem (by omega) only seed5
  have seed2 (r : ℕ) (hp : r.Prime) (d : r∣2^a+1) : r=5 ∨ r%12=1 := by
    rcases classes r hp d with five|fortyOne|mod
    · exact Or.inl five
    · subst r
      have mem41 := (facts prime (hK5 e) balance).2.1 41 (by decide) (by decide) (by decide) d
      exact (not41 (only 41 mem41 (by decide)).symm).elim
    · exact Or.inr mod
  exact ⟨distinct,not41,noFive,noTwo,supplier,seed2,seed5⟩

end Erdos1052.ForcedCore
