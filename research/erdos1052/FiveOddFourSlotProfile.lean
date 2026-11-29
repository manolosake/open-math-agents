import research.erdos1052.FiveOddFourGate

/-!
# A bounded divisibility screen for the four-modulo-eight branch
-/


namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourSlotFloor (large : Bool) (p : ℕ) : Prop :=
  if large then 102793≤p else p=997 ∨ 102793≤p

def oddFourTrialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

def oddFourSlotGate (missing : ℕ) (large : Bool) (p : ℕ) : Bool :=
  decide ((p=3 ∨ p%3=1) ∧ (85<p ∨ p∈oddFourCore) ∧ p≠missing ∧
    ¬3∣p+1 ∧ ¬313∣p+1 ∧ ¬missing∣p+1) &&
  (if large then decide (499∣p+1 → 102793≤p) else decide (499∣p+1 → p=997 ∨ 102793≤p)) &&
  oddFourSlots.all (fun s => decide (p=s.2 ∨ ¬s.1∣p+1)) &&
  oddFourTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p))

def oddFourSlotKeep (missing : ℕ) (large : Bool) (p : ℕ) : Bool :=
  if p≤30000 then oddFourSlotGate missing large p else true

theorem odd_four_slot_gate_of_no_three {a e missing : ℕ} {large : Bool} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (core : oddFourCore⊆P) (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → oddFourSlotFloor large p) :
    ∀ p∈P, ¬3∣p+1 → oddFourSlotGate missing large p = true := by
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have single5 {c : ℕ} (h : c≠5) : c∉({5}:Finset ℕ) := fun t => h (Finset.mem_singleton.mp t)
  have slots : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1≠5 ∧ s.1∣s.2+1 ∧ s.2∈oddFourCore :=
    by decide +kernel
  intro p hp no3
  have small : 85<p ∨ p∈oddFourCore := by
    by_cases le : p≤85
    · exact Or.inr ((five_odd_core_small_primes balance core p le).mp hp)
    · exact Or.inl (by omega)
  have mod3 : p=3 ∨ p%3=1 := by
    by_cases same : p=3
    · exact Or.inl same
    have nz : p%3≠0 := fun h => same
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp).1).mp (Nat.dvd_of_mod_eq_zero h)).symm)
    exact Or.inr (by omega)
  have opening : decide ((p=3 ∨ p%3=1) ∧ (85<p ∨ p∈oddFourCore) ∧ p≠missing ∧
      ¬3∣p+1 ∧ ¬313∣p+1 ∧ ¬missing∣p+1) = true :=
    decide_eq_true ⟨mod3,small,fun h => absent (h ▸ hp),no3,no313 p hp,
      fun div => absent (close missing mp m2 (single5 m5) p hp div)⟩
  have lower : (if large then decide (499∣p+1 → 102793≤p)
      else decide (499∣p+1 → p=997 ∨ 102793≤p)) = true := by
    cases large
    · change decide (499∣p+1 → p=997 ∨ 102793≤p) = true
      exact decide_eq_true (floor499 p hp)
    · change decide (499∣p+1 → 102793≤p) = true
      exact decide_eq_true (floor499 p hp)
  have slot : oddFourSlots.all (fun s => decide (p=s.2 ∨ ¬s.1∣p+1)) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨sp,s2,s5,div,mem⟩ := slots s hs
    apply decide_eq_true
    refine or_iff_not_imp_right.mpr fun d => ?_
    exact unique s.1 sp s2 (single5 s5) p hp s.2 (core mem) (by simpa using d) div
  have trial : oddFourTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p)) = true := by
    have nonunit : ∀ d∈oddFourTrialDivisors, 1<d := by decide +kernel
    apply List.all_eq_true.mpr
    intro d hd
    apply decide_eq_true
    by_cases h : p≤d
    · exact Or.inl h
    · right
      intro div
      rcases (Nat.dvd_prime (prime p hp).1).mp div with one|eq
      · have lo := nonunit d hd
        omega
      · omega
  unfold oddFourSlotGate
  rw [opening,lower,slot,trial]
  rfl

theorem odd_four_slot_gate_true {a e missing : ℕ} {large : Bool} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2)
    (core : oddFourCore⊆P) (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → oddFourSlotFloor large p) :
    ∀ p∈P, oddFourSlotGate missing large p = true := by
  have no3 := (facts prime (hK5 e) balance).2.2.2.1 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  intro p hp
  exact odd_four_slot_gate_of_no_three prime balance core absent mp m2 m5 no313 floor499 p hp (no3 p hp)

def oddFourSlotSpecial (large : Bool) : Finset ℕ := if large then {3,313,499} else {3,313}

set_option maxRecDepth 12000 in
theorem five_odd_four_slot_profile_excludes_missing {a e missing : ℕ} {large : Bool} {P : Finset ℕ}
    {rows : List ParentWeight}
    (checked : directedProfileOK (oddFourSlotSpecial large) (fun _ => oddFourSlotGate missing large) rows = true)
    (highCap : large=true → (102794/102792:ℚ) ≤ profileWeight rows 499)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangle (oddFourSlotKeep missing large) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2) (a_min : 20≤a) (e_min : 284≤e)
    (core : oddFourCore⊆P) (absent : missing∉P)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → oddFourSlotFloor large p) : False := by
  have gate := odd_four_slot_gate_true prime balance odd no2mod3 core absent mp m2 m5 no313 floor499
  have allowed (p : ℕ) (hp : p∈P) (r : ℕ) (_hr : r∈P) (_div : r∣1+p)
      (_min : ∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c) :
      (fun _ => oddFourSlotGate missing large) r p = true := gate p hp
  have range := directed_profile_ranges checked
  have no3 := (facts prime (hK5 e) balance).2.2.2.1 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFourSlotSpecial large)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    have shape : r=3 ∨ r=313 ∨ (large=true ∧ r=499) := by
      cases large <;> simp [oddFourSlotSpecial] at sr ⊢ <;> tauto
    rcases shape with rfl|rfl|⟨mode,rfl⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    have big : 102793≤p := by simpa [oddFourSlotFloor,mode] using floor499 p hp dr
    have bigQ : (102793:ℚ) ≤ p := by exact_mod_cast big
    have p2 : 2<p := by omega
    calc
      abundance p*profileWeight rows p ≤ abundance p*potential p :=
        mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
      _ = terminalFactor p := charge_eq p2
      _ ≤ 102794/102792 := by
        unfold terminalFactor
        apply (div_le_iff₀ (by linarith)).mpr
        linarith
      _ ≤ profileWeight rows 499 := highCap mode
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance allowed special
  have keep (p : ℕ) (hp : p∈L) : oddFourSlotKeep missing large p = true := by
    unfold oddFourSlotKeep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound (keep := oddFourSlotKeep missing large) range L
    (fun p hp => prime p (sub hp)) keep leaves
  have weight_pos : 0 ≤ ∏ q ∈ L, abundance q*profileWeight rows q :=
    Finset.prod_nonneg fun p _ => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds range p).1)
  have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have inequality : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*(∏ q ∈ L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) a_min)
        (coeff 5 (by norm_num) e_min) (by positivity) (by positivity)) weight_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ inequality

end Erdos1052.ForcedCore
