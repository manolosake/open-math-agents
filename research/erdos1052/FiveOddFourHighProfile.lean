import research.erdos1052.FiveOddFourSlotProfile

/-!
# A profile with exact caps on the occupied shifts
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHighSpecial : Finset ℕ := {3,7,13,19,31,37,79,157,313,499}

def oddFourHighTrialDivisors : List ℕ :=
  [67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,
    167,173,179,181,191,193,197,199]

def oddFourHighGate (p : ℕ) : Bool :=
  oddFourSlotGate 11 true p &&
  oddFourHighTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p))

def oddFourHighKeep (p : ℕ) : Bool :=
  if p≤30000 then oddFourHighGate p else true

private theorem odd_four_high_gate_true {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → 102793≤p) : ∀ p∈P, oddFourHighGate p = true := by
  have absent : 11∉P := fun h => no2mod3 11 h (by decide)
  have gate := odd_four_slot_gate_true (large:=true) prime balance odd no2mod3 core absent
    (by decide) (by decide) (by decide) no313 floor499
  have nonunit : ∀ d∈oddFourHighTrialDivisors, 1<d := by decide +kernel
  intro p hp
  simp only [oddFourHighGate,Bool.and_eq_true]
  refine ⟨gate p hp,List.all_eq_true.mpr ?_⟩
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

set_option maxRecDepth 12000 in
theorem five_odd_four_high_excludes {a e : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourHighSpecial (fun _ => oddFourHighGate) rows = true)
    (highCap : (102794/102792:ℚ)≤profileWeight rows 499)
    (slotCap : ∀ s∈oddFourSlots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangle oddFourHighKeep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2) (a_min : 20≤a) (e_min : 284≤e)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → 102793≤p) : False := by
  have gate := odd_four_high_gate_true prime balance odd no2mod3 core no313 floor499
  have allowed (p : ℕ) (hp : p∈P) (r : ℕ) (_hr : r∈P) (_div : r∣1+p)
      (_min : ∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c) :
      (fun _ => oddFourHighGate) r p = true := gate p hp
  have range := directed_profile_ranges checked
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ s.2∈oddFourCore := by decide +kernel
  have specialData : ∀ r∈oddFourHighSpecial, r=3 ∨ r=313 ∨ r=499 ∨
      ∃ s∈oddFourSlots, s.1=r := by
    decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFourHighSpecial)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · have big : 102793≤p := floor499 p hp dr
      have bigQ : (102793:ℚ)≤p := by exact_mod_cast big
      have p2 : 2<p := by omega
      calc
        abundance p*profileWeight rows p ≤ abundance p*potential p :=
          mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
        _ = terminalFactor p := charge_eq p2
        _ ≤ 102794/102792 := by
          unfold terminalFactor
          apply (div_le_iff₀ (by linarith)).mpr
          linarith
        _ ≤ profileWeight rows 499 := highCap
    · obtain ⟨sp,s2,s5,sd,mem⟩ := slotData s hs
      have same : p=s.2 := unique s.1 sp s2 s5 p hp s.2 (core mem) (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance allowed special
  have keep (p : ℕ) (hp : p∈L) : oddFourHighKeep p = true := by
    unfold oddFourHighKeep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound (keep := oddFourHighKeep) range L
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

/-- A profile row checks each candidate only until it is excluded or its weight is bounded. -/
theorem windowValue_le_of_cases {permitted : ℕ → Bool} {K r : ℕ} {w : ℕ → ℚ} {cap : ℚ}
    (one : 1≤cap) (tail : parentTail K r≤cap)
    (entries : ∀ i : Fin K, permitted (primeParent r i.val)=false ∨
      abundance (primeParent r i.val)*w (primeParent r i.val)≤cap) :
    windowValue permitted K w r≤cap := by
  have maxBound (xs : List ℚ) (all : ∀ x∈xs, x≤cap) : maxList (parentTail K r) xs≤cap := by
    induction xs with
    | nil => exact tail
    | cons x xs ih =>
      change max x (maxList (parentTail K r) xs)≤cap
      exact max_le (all x List.mem_cons_self) (ih (fun y hy => all y (List.mem_cons_of_mem x hy)))
  unfold windowValue
  apply maxBound
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain excluded | charge := entries ⟨i,List.mem_range.mp hi⟩
  · change permitted (primeParent r i) = false at excluded
    simpa only [excluded,Bool.false_eq_true,if_false] using one
  · change abundance (primeParent r i)*w (primeParent r i)≤cap at charge
    change (if permitted (primeParent r i) then abundance (primeParent r i)*w (primeParent r i) else 1)≤cap
    split
    · exact charge
    · exact one

end Erdos1052.ForcedCore
