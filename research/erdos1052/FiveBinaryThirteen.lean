import research.erdos1052.FiveTerminalSourceChoices

/-!
# The five candidate suppliers when the binary seed supplies 13

For a binary exponent equal to six modulo twelve, 13 divides the binary
seed. This rules out a shifted supplier of 13, and its own shift consumes
the unique copy of 7. The terminal profile then works at any five-adic
exponent at least 41, including multiples of four.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

theorem five_binary13_screen {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (terminal : a%12=6) (exceptional : ℕ → Bool)
    (cases : ∀ p ∈ P, 3 ∣ p+1 → exceptional p = true) :
    (∀ p ∈ P, fiveTerminalScreen exceptional p = true) ∧ (∀ p ∈ P, ¬13 ∣ 1+p) := by
  have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  obtain ⟨_,fromTwo,unique,noShift,_,_,_,_⟩ := facts prime hK balance
  have d13 : 13 ∣ 2^a+1 := by
    rw [Nat.add_comm]
    exact (show 13 ∣ 1+2^6 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=6) terminal)
  have h13 := fromTwo 13 (by decide) (by decide) (by decide) d13
  have no13 := noShift 13 (by decide) (by decide) (by decide) d13
  refine ⟨?_,fun p hp => by simpa only [Nat.add_comm 1 p] using no13 p hp⟩
  intro p hp
  have pp := (prime p hp).1
  have gate (d : ℕ) (hd : 2≤d) : p≤d ∨ ¬d ∣ p := by
    by_cases le : p≤d
    · exact Or.inl le
    · refine Or.inr fun div => ?_
      rcases (Nat.dvd_prime pp).mp div with one | eq <;> omega
  have mod3 : p=3 ∨ p%3=1 ∨ exceptional p = true := by
    by_cases h : p=3
    · exact Or.inl h
    have nzero : p%3 ≠ 0 := fun z => h
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)).symm)
    by_cases one : p%3=1
    · exact Or.inr (Or.inl one)
    exact Or.inr (Or.inr (cases p hp (by omega)))
  have seven : p=13 ∨ ¬7 ∣ p+1 := by
    by_cases eq : p=13
    · exact Or.inl eq
    exact Or.inr fun div => eq (unique 7 (by decide) (by decide) (by decide) p hp 13 h13 div (by decide))
  simp only [fiveTerminalScreen,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨mod3,permittedParent_of_prime pp pp.not_dvd_one (by simp)⟩,
    gate 37 (by decide)⟩,gate 41 (by decide)⟩,gate 43 (by decide)⟩,seven⟩,no13 p hp⟩

theorem five_binary13_source_lt251 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (terminal : a%12=6) :
    ∃ p ∈ P, 3 ∣ p+1 ∧ p<251 := by
  by_contra absent
  have large (p : ℕ) (hp : p ∈ P) (div : 3 ∣ p+1) : decide (251≤p) = true := by
    apply decide_eq_true
    exact le_of_not_gt (fun h => absent ⟨p,hp,div,h⟩)
  obtain ⟨permitted,no13⟩ := five_binary13_screen prime balance terminal _ large
  exact five_profile_balance_impossible five_source251_profile_checked five_source251_numeric_gap
    a_min e_min prime balance permitted no13

set_option maxRecDepth 8192 in
theorem five_binary13_source_choices {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5 ∉ P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (terminal : a%12=6) :
    ∃ q ∈ P, 3 ∣ q+1 ∧ (q=11 ∨ q=23 ∨ q=29 ∨ q=47 ∨ q=59) := by
  obtain ⟨q,hq,div,small⟩ := five_binary13_source_lt251 prime balance a_min e_min terminal
  have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  obtain ⟨close,fromTwo,unique,noShift,_,square,_,_⟩ := facts prime hK balance
  have d13 : 13 ∣ 2^a+1 := by
    rw [Nat.add_comm]
    exact (show 13 ∣ 1+2^6 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=6) terminal)
  have h13 := fromTwo 13 (by decide) (by decide) (by decide) d13
  have only (r : ℕ) (hr : r ∈ P) (supply : 3 ∣ r+1) : r=q :=
    unique 3 (by decide) (by decide) (by decide) r hr q hq supply div
  have other (r : ℕ) (pr : r.Prime) (r2 : r≠2) (r5 : r ∉ ({5} : Finset ℕ))
      (supply : 3 ∣ r+1) (dvd : r ∣ q+1) : q=r :=
    (only r (close r pr r2 r5 q hq dvd) supply).symm
  have no7 : ¬7 ∣ q+1 := by
    intro d
    have eq := unique 7 (by decide) (by decide) (by decide) q hq 13 h13 d (by decide)
    omega
  have no9 : ¬9 ∣ q+1 := square 3 (by decide) (by decide) (by decide) q hq
  have sieve : ∀ i : Fin 251, i.val.Prime → i.val≠2 → i.val≠5 → 3 ∣ i.val+1 →
      ¬9 ∣ i.val+1 → ¬7 ∣ i.val+1 → ¬13 ∣ i.val+1 →
      (11 ∣ i.val+1 → i.val=11) → (17 ∣ i.val+1 → i.val=17) →
      (23 ∣ i.val+1 → i.val=23) → (29 ∣ i.val+1 → i.val=29) →
      (i.val=11 ∨ i.val=23 ∨ i.val=29 ∨ i.val=47 ∨ i.val=59) ∨
        i.val=113 ∨ fiveMediumSources i.val = true := by decide +kernel
  have result := sieve ⟨q,small⟩ (prime q hq).1 (prime q hq).2
    (fun h => five_absent (h ▸ hq)) div no9 no7
    (noShift 13 (by decide) (by decide) (by decide) d13 q hq)
    (other 11 (by decide) (by decide) (by decide) (by decide))
    (other 17 (by decide) (by decide) (by decide) (by decide))
    (other 23 (by decide) (by decide) (by decide) (by decide))
    (other 29 (by decide) (by decide) (by decide) (by decide))
  refine ⟨q,hq,div,?_⟩
  rcases result with named | h113 | medium
  · exact named
  · change q=113 at h113
    have absent37 : 37 ∉ P := by
      intro h37
      have eq := unique 19 (by decide) (by decide) (by decide) 113 (h113 ▸ hq) 37 h37 (by decide) (by decide)
      omega
    obtain ⟨screen,no13⟩ := five_binary13_screen prime balance terminal (fun p => decide (p=113))
      (fun p hp d => decide_eq_true ((only p hp d).trans h113))
    exact (five_profile_balance_impossible five_source_113_checked five_source_113_numeric_gap
      a_min e_min prime balance (fun p hp => by
        simp only [fiveSource113Permitted,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨screen p hp,fun h => absent37 (h ▸ hp)⟩) no13).elim
  · change fiveMediumSources q = true at medium
    obtain ⟨screen,no13⟩ := five_binary13_screen prime balance terminal fiveMediumSources
      (fun p hp d => by simpa only [only p hp d] using medium)
    exact (five_profile_balance_impossible five_source_medium_checked five_source_medium_numeric_gap
      a_min e_min prime balance screen no13).elim

end Erdos1052.ForcedCore
