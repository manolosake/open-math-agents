import research.erdos1052.FiveTerminalSourceCutoff

/-!
# Bound 19 when the two-adic exponent is odd and the five-power seed supplies 13

An odd two-adic exponent already supplies 3 from its seed. A large exponent
would force a simple supplier of 3 as well, contradicting unitary balance.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one kernel_balance_one)

theorem five_terminal_odd_exponent_bound {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (e_min : 41≤e) (terminal : e%4=2) : a≤19 := by
  by_contra! large
  have a_min : 20≤a := by omega
  obtain ⟨q,mem,div,_⟩ := five_terminal_source_lt251 prime balance a_min e_min terminal
  have hK (p : ℕ) (pr : p.Prime) (d : p ∣ 5^e) : p ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  have exclude := (facts prime hK balance).2.2.2.1
  exact exclude 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd)) q mem div

theorem five_unitary_terminal_odd_bound {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (odd : Odd (padicValNat 2 n)) (e_min : 41 ≤ n.factorization 5)
    (terminal : n.factorization 5 % 4 = 2) : padicValNat 2 n ≤ 19 := by
  have nz := perfect.2.ne'
  have five_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five,(dvd_pow_self 5 two_ne_zero).trans ((repeated 5).mpr rfl).2.2,nz⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (p5 : p ≠ 5) :
      n.factorization p = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact p5 ((repeated p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  obtain ⟨prime,balance⟩ := kernel_balance_one perfect five_mem (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  exact five_terminal_odd_exponent_bound prime balance odd e_min terminal

end Erdos1052.ForcedCore
