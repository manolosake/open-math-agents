import research.erdos1052.FiveOddFourHighProfile

/-! Abundancy profiles for 997 when its own simple supplier is large. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour997Slots : List (ℕ × ℕ) := oddFourSlots ++ [(499,997)]

def oddFour997Special : Finset ℕ := {3,7,13,19,31,37,79,157,313,499}

def oddFour997Gate (missing p : ℕ) : Bool :=
  oddFourSlotGate missing false p &&
    oddFourHighTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p)) &&
    decide ((499∣p+1 → p=997) ∧ (997∣p+1 → 121633≤p))

def oddFour997Keep (missing p : ℕ) : Bool :=
  if p≤30000 then oddFour997Gate missing p else true

set_option maxRecDepth 12000 in
theorem five_odd_four_997_gate {a e missing : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (supplier : ∃ p∈P, 997∣p+1 ∧ 121633≤p) :
    ∀ p∈P, oddFour997Gate missing p=true := by
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have fixed499 (p : ℕ) (hp : p∈P) (div : 499∣p+1) : p=997 :=
    unique 499 (by decide +kernel) (by decide) (by decide) p hp 997 p997 div (by decide)
  have first := odd_four_slot_gate_true (large:=false) prime balance odd no2mod3
    core absent mp m2 m5 no313 (fun p hp d => by
      unfold oddFourSlotFloor
      exact Or.inl (fixed499 p hp d))
  have nonunit : ∀ d∈oddFourHighTrialDivisors, 1<d := by decide +kernel
  obtain ⟨r,hr,div,large⟩ := supplier
  intro p hp
  simp only [oddFour997Gate,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨first p hp,List.all_eq_true.mpr ?_⟩,fixed499 p hp,?_⟩
  · intro d hd
    apply decide_eq_true
    by_cases h : p≤d
    · exact Or.inl h
    · right
      intro eq
      rcases (Nat.dvd_prime (prime p hp).1).mp eq with one|same
      · have lo := nonunit d hd
        omega
      · omega
  · intro pd
    rwa [unique 997 (by decide +kernel) (by decide) (by decide) p hp r hr pd div]

set_option maxRecDepth 12000 in
theorem five_odd_four_997_excludes {a e missing : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFour997Special (fun _ => oddFour997Gate missing) rows = true)
    (slotCap : ∀ s∈oddFour997Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangle (oddFour997Keep missing) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (core : oddFourCore⊆P) (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (supplier : ∃ p∈P, 997∣p+1 ∧ 121633≤p) : False := by
  have gate := five_odd_four_997_gate prime balance odd no2mod3 core absent mp m2 m5 no313 p997 supplier
  have range := directed_profile_ranges checked
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFour997Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ (s.2∈oddFourCore ∨ s.2=997) := by decide +kernel
  have specialData : ∀ r∈oddFour997Special, r=3 ∨ r=313 ∨
      ∃ s∈oddFour997Slots, s.1=r := by decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFour997Special)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · obtain ⟨sp,s2,s5,sd,whereMem⟩ := slotData s hs
      have mem : s.2∈P := whereMem.elim (fun h => core h) (fun h => h.symm ▸ p997)
      have same : p=s.2 := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance (fun p hp _ _ _ _ => gate p hp) special
  have keep (p : ℕ) (hp : p∈L) : oddFour997Keep missing p=true := by
    unfold oddFour997Keep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound (keep := oddFour997Keep missing) range L
    (fun p hp => prime p (sub hp)) keep leaves
  have weight_pos : 0 ≤ ∏ q∈L, abundance q*profileWeight rows q :=
    Finset.prod_nonneg fun q _ => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds range q).1)
  have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have impossible : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*(∏ q∈L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) minimum)
        (coeff 5 (by norm_num) emin) (by positivity) (by positivity)) weight_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ impossible

end Erdos1052.ForcedCore
