import research.erdos1052.FiveKernelLeafBound

/-!
# From unitary perfection to the terminal-13 leaf estimate

We use the balance and uniqueness arguments of @adammcarter, the
terminal-13 observation of @SebastianSzturo, and the large-source
certificate proposed by @MacChan1203.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul)

theorem five_kernel_terminal13_leaf_lower {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (a_min : 20 ≤ padicValNat 2 n) (e_min : 41 ≤ n.factorization 5)
    (terminal : n.factorization 5 % 4 = 2)
    (large : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q+1 → 5000 ≤ q) :
    ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
        ∏ q ∈ L, abundance q*profileWeight fiveLargeSourceRows q := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ))
  have nz := perfect.2.ne'
  have five_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five,(dvd_pow_self 5 two_ne_zero).trans ((repeated 5).mpr rfl).2.2,nz⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (p5 : p ≠ 5) :
      n.factorization p = 1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact p5 ((repeated p).mp ⟨prime,p2,(prime.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  obtain ⟨prime,balance⟩ := kernel_balance_one perfect five_mem (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have only_five (c : ℕ) (hc : c.Prime) (d : c ∣ 5 ^ n.factorization 5) :
      c ∈ ({5} : Finset ℕ) := Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow d))
  have div13 : 13 ∣ 1+5^n.factorization 5 :=
    (show 13 ∣ 1+5^2 by decide).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2) terminal)
  have no13 (q : ℕ) (hq : q ∈ P) : ¬13 ∣ 1+q := by
    have unique := (facts prime only_five balance).2.2.2.2.2.2.2
    simpa only [Nat.add_comm 1 q] using
      unique 13 (by decide) (by decide) (by decide) div13 q hq
  have permits (p : ℕ) (hp : p ∈ P) : fiveLargeSourcePermitted p = true := by
    obtain ⟨erased,not_five⟩ := Finset.mem_filter.mp hp
    have pmem := Finset.mem_of_mem_erase erased
    have p2 := Finset.ne_of_mem_erase erased
    have p5 : p ≠ 5 := fun e => not_five (Finset.mem_singleton.mpr e)
    have pp := (prime p hp).1
    apply five_large_source_permitted_of_prime pp
    by_cases p3 : p=3
    · exact Or.inl p3
    by_cases one : p%3=1
    · exact Or.inr (Or.inl one)
    have nzmod : p%3 ≠ 0 := fun h => p3
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
    exact Or.inr (Or.inr (large p pmem p2 p5 (by omega)))
  obtain ⟨L,sub,leaves,bound⟩ := five_kernel_profile_leaf_bound prime balance permits no13
  refine ⟨L,fun q hq => prime q (sub hq),leaves,?_⟩
  have seed5 : (1+(5:ℚ)^n.factorization 5)/(5:ℚ)^n.factorization 5 =
      1+1/(5:ℚ)^n.factorization 5 := by rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at bound
  have coeff (b : ℚ) (hb : 1 ≤ b) {i j : ℕ} (h : i ≤ j) :
      1 + 1/b^j ≤ 1 + 1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have weights : 0 ≤ ∏ q ∈ L, abundance q * profileWeight fiveLargeSourceRows q := by
    apply Finset.prod_nonneg
    intro p _
    exact mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (fiveProfile_bounds five_large_source_profile_checked p).1)
  exact bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (coeff 2 (by norm_num) a_min) (coeff 5 (by norm_num) e_min)
      (by positivity) (by positivity)) weights)

end Erdos1052.ForcedCore
