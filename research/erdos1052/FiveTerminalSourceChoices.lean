import research.erdos1052.FiveTerminalSourceCutoff

/-!
# The five possible simple suppliers in the terminal-13 balance

The classification was proposed in @MacChan1203's note 224098. Under the
two exponent lower bounds, the large-supplier certificate leaves only
primes below 251. Exact divisibility then leaves ten values. Two rational
profile estimates eliminate 113 and the other four excess values.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)

def fiveMediumSources (p : ℕ) : Bool := decide (p=149 ∨ p=191 ∨ p=227 ∨ p=239)

def fiveSource113Permitted (p : ℕ) : Bool :=
  fiveTerminalScreen (fun s => decide (s=113)) p && decide (p≠37)

def fiveSource113Rows : List ParentWeight := [
  ⟨3, 31, (95/94 : ℚ)⟩,
  ⟨7, 1, (14/13 : ℚ)⟩,
  ⟨13, 0, (1/1 : ℚ)⟩,
  ⟨19, 3, (76/75 : ℚ)⟩,
  ⟨31, 1, (248/243 : ℚ)⟩,
  ⟨61, 3, (244/243 : ℚ)⟩,
  ⟨113, 4, (565/564 : ℚ)⟩
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem five_source_113_checked :
    fiveProfileOK fiveSource113Permitted fiveSource113Rows = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem five_source_113_numeric_gap :
    (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight fiveSource113Rows 3)*
      fiveProfileRootRectangle fiveSource113Rows/(1-fiveRootTailLoss)) < 2 := by
  decide +kernel

def fiveSourceMediumRows : List ParentWeight := [
  ⟨3, 45, (5000/4963 : ℚ)⟩,
  ⟨7, 1, (14/13 : ℚ)⟩,
  ⟨13, 0, (1/1 : ℚ)⟩,
  ⟨19, 1, (10640/10209 : ℚ)⟩,
  ⟨31, 1, (4960/4869 : ℚ)⟩,
  ⟨37, 1, (10360/10209 : ℚ)⟩,
  ⟨61, 7, (4880/4869 : ℚ)⟩,
  ⟨73, 12, (10220/10209 : ℚ)⟩,
  ⟨79, 1, (10112/10011 : ℚ)⟩,
  ⟨127, 12, (20320/20307 : ℚ)⟩,
  ⟨149, 9, (14900/14889 : ℚ)⟩,
  ⟨157, 1, (10048/10011 : ℚ)⟩,
  ⟨191, 10, (2101/2100 : ℚ)⟩,
  ⟨199, 1, (6368/6351 : ℚ)⟩,
  ⟨227, 1, (454/453 : ℚ)⟩,
  ⟨239, 4, (1195/1194 : ℚ)⟩,
  ⟨313, 6, (10016/10011 : ℚ)⟩,
  ⟨397, 15, (6352/6351 : ℚ)⟩,
  ⟨487, 9, (4870/4869 : ℚ)⟩,
  ⟨499, 1, (7984/7971 : ℚ)⟩,
  ⟨997, 1, (7976/7971 : ℚ)⟩,
  ⟨1249, 3, (4996/4995 : ℚ)⟩,
  ⟨1459, 1, (10213/10209 : ℚ)⟩,
  ⟨1489, 9, (14890/14889 : ℚ)⟩,
  ⟨1993, 3, (7972/7971 : ℚ)⟩,
  ⟨1999, 3, (7996/7995 : ℚ)⟩,
  ⟨2383, 8, (21447/21446 : ℚ)⟩,
  ⟨2503, 3, (10012/10011 : ℚ)⟩,
  ⟨2539, 1, (20312/20307 : ℚ)⟩,
  ⟨2917, 6, (20419/20418 : ℚ)⟩,
  ⟨5077, 3, (20308/20307 : ℚ)⟩
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem five_source_medium_checked :
    fiveProfileOK (fiveTerminalScreen fiveMediumSources) fiveSourceMediumRows = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem five_source_medium_numeric_gap :
    (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight fiveSourceMediumRows 3)*
      fiveProfileRootRectangle fiveSourceMediumRows/(1-fiveRootTailLoss)) < 2 := by
  decide +kernel


theorem five_terminal_source_choices {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5 ∉ P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (terminal : e%4=2) :
    ∃ q ∈ P, 3 ∣ q+1 ∧ (q=11 ∨ q=23 ∨ q=29 ∨ q=47 ∨ q=59) := by
  obtain ⟨q,hq,div,small⟩ := five_terminal_source_lt251 prime balance a_min e_min terminal
  have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  obtain ⟨close,_,unique,_,_,square,fromFive,noShift⟩ := facts prime hK balance
  have d13 : 13 ∣ 1+5^e := (show 13 ∣ 1+5^2 by decide).trans
    (one_add_pow_dvd_of_odd_mul (e0:=2) terminal)
  have h13 := fromFive 13 (by decide) (by decide) (by decide) d13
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
    obtain ⟨screen,no13⟩ := five_terminal_screen_of_balance prime balance terminal (fun p => decide (p=113))
      (fun p hp d => decide_eq_true ((only p hp d).trans h113))
    exact (five_profile_balance_impossible five_source_113_checked five_source_113_numeric_gap
      a_min e_min prime balance (fun p hp => by
        simp only [fiveSource113Permitted,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨screen p hp,fun h => absent37 (h ▸ hp)⟩) no13).elim
  · change fiveMediumSources q = true at medium
    obtain ⟨screen,no13⟩ := five_terminal_screen_of_balance prime balance terminal fiveMediumSources
      (fun p hp d => by simpa only [only p hp d] using medium)
    exact (five_profile_balance_impossible five_source_medium_checked five_source_medium_numeric_gap
      a_min e_min prime balance screen no13).elim

end Erdos1052.ForcedCore
