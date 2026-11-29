import research.erdos1052.FiveTerminalBudgets

/-!
# The prime factors of both seeds in the terminal-13 branch

After discarding the exceptional factors 5 and 2 from the two seeds,
respectively, all seed primes are 1 modulo 12. The squarefree balance at
each simple prime prevents a second factor 2 modulo 3 from the quotient.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 S_sq mod_four_of_dvd_one_add_pow_even one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_two_mod_four)

private theorem one_mod_twelve {p : ℕ} (h3 : p%3=1) (h4 : p%4=1) : p%12=1 := by
  have table : ∀ i : Fin 12, i.val%3=1 → i.val%4=1 → i.val=1 := by decide
  exact table ⟨p%12,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd p (by decide : 3∣12)).trans h3)
    ((Nat.mod_mod_of_dvd p (by decide : 4∣12)).trans h4)

private theorem no_binary_five_copy {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hq : q∈P) (qm : q%3=2)
    (only : ∀ p ∈ P, 3∣p+1 → p=q) : ¬q∣2^a+1 := by
  have halfNo : ¬5∣a/2 := by
    have noFive := (five_terminal_binary_sieve prime balance low terminal).2.1
    omega
  have zero := padicValNat.eq_zero_of_not_dvd halfNo
  intro div
  have odd := (five_low_supplier_parity prime five_absent balance low hq qm only).mp div
  rw [zero] at odd
  exact (by decide : ¬Odd (0:ℕ)) odd

theorem five_even_seed_mod_three {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (positive : 0<e) (even : Even e) (only : ∀ p∈P, 3∣p+1 → p=q)
    {r : ℕ} (rp : r.Prime) (r2 : r≠2) (div : r∣1+5^e) : r%3=1 := by
  have eEven := Nat.even_iff.mp even
  have p3 := (show 5^2 ≡ 1 [MOD 3] by decide).pow (e/2)
  rw [←pow_mul,show 2*(e/2)=e by omega,one_pow] at p3
  change 5^e%3=1 at p3
  by_contra! bad
  have nonzero : r%3≠0 := by
    intro zero
    have factor := (Nat.dvd_of_mod_eq_zero zero).trans div
    omega
  have r3 : r%3=2 := by omega
  have fromFive := (facts prime (hK5 e) balance).2.2.2.2.2.2.1
  have noFive : ¬5∣1+5^e := fun h => (by decide : ¬5∣1)
    ((Nat.dvd_add_left (dvd_pow_self 5 positive.ne')).mp h)
  have r5 : r≠5 := fun h => noFive (h ▸ div)
  have mem := fromFive r rp r2 (fun h => r5 (Finset.mem_singleton.mp h)) div
  have eq := only r mem (by omega)
  let F := 1+5^e
  let B := F/2
  have p4 := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
  rw [one_pow] at p4
  change 5^e%4=1 at p4
  have f4 : F%4=2 := by dsimp [F]; omega
  have f3 : F%3=2 := by dsimp [F]; omega
  have decomp : F=2*B := by dsimp [B]; omega
  have modB : B%3=1 := by omega
  have oddB : ¬2∣B := by omega
  have no5F : ¬5∣F := noFive
  have no5B : ¬5∣B := fun h => no5F (decomp ▸ dvd_mul_of_dvd_right h 2)
  have bdiv : r∣B := by
    change r∣F at div
    rw [decomp] at div
    exact (rp.dvd_mul.mp div).resolve_left fun h =>
      r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)
  obtain ⟨t,ht⟩ := bdiv
  have t3 : t%3=2 := by
    have mod := (Nat.mul_mod r t 3).symm.trans (ht ▸ modB)
    rw [r3] at mod
    omega
  obtain ⟨s,sp,sd,s3⟩ := exists_prime_mod3 t t3
  have sB : s∣B := sd.trans ⟨r,ht.trans (Nat.mul_comm _ _)⟩
  have s2 : s≠2 := fun h => oddB (h ▸ sB)
  have s5 : s≠5 := fun h => no5B (h ▸ sB)
  have sF : s∣F := by rw [decomp]; exact dvd_mul_of_dvd_right sB 2
  have smem := fromFive s sp s2 (fun h => s5 (Finset.mem_singleton.mp h)) sF
  have same : s=r := (only s smem (by omega)).trans eq.symm
  have sq : r*r∣B := ht ▸ Nat.mul_dvd_mul_left r (same ▸ sd)
  have sqF : r*r∣F := by rw [decomp]; exact dvd_mul_of_dvd_right sq 2
  exact S_sq prime (hK5 e) balance rp r2 (fun h => r5 (Finset.mem_singleton.mp h))
    ((sqF.mul_left _).trans (dvd_mul_right _ _))

theorem five_terminal_seed_classes {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hq : q∈P) (qm : q%3=2)
    (only : ∀ p ∈ P, 3∣p+1 → p=q) :
    (∀ r : ℕ, r.Prime → r∣2^a+1 → r=5 ∨ r%12=1) ∧
    (∀ r : ℕ, r.Prime → r∣1+5^e → r=2 ∨ r%12=1) := by
  have aEven := Nat.even_iff.mpr (by omega : a%2=0)
  have eEven := Nat.even_iff.mpr (by omega : e%2=0)
  obtain ⟨_,fromTwo,_,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have mod_3 (r : ℕ) (pr : r.Prime) (r4 : r%4=1) : r%3=1 ∨ r%3=2 := by
    have noZero : r%3≠0 := fun h => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    omega
  constructor
  · intro r rp div
    by_cases r5 : r=5
    · exact Or.inl r5
    have r2 : r≠2 := by
      rintro rfl
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp div)
    have r4 := mod_four_of_dvd_one_add_pow_even rp r2 aEven
      (by simpa only [Nat.add_comm 1 (2^a)] using div : r∣1+2^a)
    rcases mod_3 r rp r4 with r1|r3
    · exact Or.inr (one_mod_twelve r1 r4)
    have mem := fromTwo r rp r2 (fun h => r5 (Finset.mem_singleton.mp h)) div
    have eq := only r mem (by omega)
    exact (no_binary_five_copy prime five_absent balance low terminal hq qm only (eq ▸ div)).elim
  · intro r rp div
    by_cases r2 : r=2
    · exact Or.inl r2
    have r4 := mod_four_of_dvd_one_add_pow_even rp r2 eEven div
    exact Or.inr (one_mod_twelve (five_even_seed_mod_three prime balance (by omega) eEven only rp r2 div) r4)

end Erdos1052.ForcedCore
