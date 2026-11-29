import research.erdos1052.FiveFixedSourceExclusion

/-!
# A simple supplier below 251 in the terminal-13 case

When the five-power exponent is two modulo four, the five-power seed
supplies 13 and the shift at 13 supplies 7. These facts restrict every
parent in the finite weight certificate. This implements the uniform
cutoff step of @MacChan1203's terminal-13 analysis.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

def fiveTerminalScreen (exceptional : ℕ → Bool) (p : ℕ) : Bool :=
  decide (p=3 ∨ p%3=1 ∨ exceptional p = true) && permittedParent 1 ∅ p &&
    decide (p≤37 ∨ ¬37 ∣ p) && decide (p≤41 ∨ ¬41 ∣ p) && decide (p≤43 ∨ ¬43 ∣ p) &&
    decide (p=13 ∨ ¬7 ∣ p+1) && decide (¬13 ∣ p+1)

theorem five_terminal_screen_of_balance {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (terminal : e%4=2) (exceptional : ℕ → Bool)
    (cases : ∀ p ∈ P, 3 ∣ p+1 → exceptional p = true) :
    (∀ p ∈ P, fiveTerminalScreen exceptional p = true) ∧ (∀ p ∈ P, ¬13 ∣ 1+p) := by
  have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  obtain ⟨_,_,unique,_,_,_,fromFive,noShift⟩ := facts prime hK balance
  have d13 : 13 ∣ 1+5^e := (show 13 ∣ 1+5^2 by decide).trans
    (one_add_pow_dvd_of_odd_mul (e0:=2) terminal)
  have h13 := fromFive 13 (by decide) (by decide) (by decide) d13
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

def fiveSource251Rows : List ParentWeight := [
  ⟨3, 66, (201/200 : ℚ)⟩,
  ⟨7, 1, (14/13 : ℚ)⟩,
  ⟨13, 0, (1/1 : ℚ)⟩,
  ⟨19, 1, (760/729 : ℚ)⟩,
  ⟨31, 1, (2976/2921 : ℚ)⟩,
  ⟨37, 1, (740/729 : ℚ)⟩,
  ⟨61, 6, (2928/2921 : ℚ)⟩,
  ⟨73, 9, (730/729 : ℚ)⟩,
  ⟨79, 1, (1264/1251 : ℚ)⟩,
  ⟨127, 5, (3429/3424 : ℚ)⟩,
  ⟨157, 1, (1256/1251 : ℚ)⟩,
  ⟨199, 1, (597/595 : ℚ)⟩,
  ⟨257, 5, (1542/1541 : ℚ)⟩,
  ⟨263, 3, (6312/6305 : ℚ)⟩,
  ⟨269, 2, (807/806 : ℚ)⟩,
  ⟨281, 2, (843/842 : ℚ)⟩,
  ⟨313, 3, (1252/1251 : ℚ)⟩,
  ⟨317, 2, (951/950 : ℚ)⟩,
  ⟨347, 2, (1041/1040 : ℚ)⟩,
  ⟨353, 4, (1765/1764 : ℚ)⟩,
  ⟨359, 2, (1077/1076 : ℚ)⟩,
  ⟨383, 1, (766/765 : ℚ)⟩,
  ⟨397, 2, (1191/1190 : ℚ)⟩,
  ⟨487, 5, (2922/2921 : ℚ)⟩,
  ⟨499, 1, (7984/7971 : ℚ)⟩,
  ⟨761, 8, (6849/6848 : ℚ)⟩,
  ⟨997, 1, (7976/7971 : ℚ)⟩,
  ⟨1051, 5, (6306/6305 : ℚ)⟩,
  ⟨1123, 2, (3369/3368 : ℚ)⟩,
  ⟨1249, 2, (3747/3746 : ℚ)⟩,
  ⟨1877, 1, (3754/3753 : ℚ)⟩,
  ⟨1993, 3, (7972/7971 : ℚ)⟩,
  ⟨1999, 2, (5997/5996 : ℚ)⟩
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem five_source251_profile_checked :
    fiveProfileOK (fiveTerminalScreen (fun p => decide (251≤p))) fiveSource251Rows = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem five_source251_numeric_gap :
    (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight fiveSource251Rows 3)*
      fiveProfileRootRectangle fiveSource251Rows/(1-fiveRootTailLoss)) < 2 := by
  decide +kernel

theorem five_terminal_source_lt251 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (terminal : e%4=2) :
    ∃ p ∈ P, 3 ∣ p+1 ∧ p<251 := by
  by_contra absent
  have large (p : ℕ) (hp : p ∈ P) (div : 3 ∣ p+1) : decide (251≤p) = true := by
    apply decide_eq_true
    exact le_of_not_gt (fun h => absent ⟨p,hp,div,h⟩)
  obtain ⟨permitted,no13⟩ := five_terminal_screen_of_balance prime balance terminal _ large
  exact five_profile_balance_impossible five_source251_profile_checked five_source251_numeric_gap
    a_min e_min prime balance permitted no13

end Erdos1052.ForcedCore
