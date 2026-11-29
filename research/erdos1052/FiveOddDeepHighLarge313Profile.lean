import research.erdos1052.FiveOddDeepHighProfile

/-! Abundancy bounds when the simple suppliers of 313 and 499 are both large. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddDeepLarge313Special : Finset ℕ := {3,7,13,19,31,37,79,157}

def oddDeepLarge313ExcludedFactors : List ℕ := [11,43,227,257,587,593,997]

def oddDeepLarge313TrialDivisors : List ℕ := [227,277,347,463,587]

def oddDeepLarge313Gate (p : ℕ) : Bool :=
  oddDeepHighGate 2503 p &&
    oddDeepLarge313ExcludedFactors.all (fun d => decide (¬d∣p+1)) &&
    oddDeepLarge313TrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p))

def oddDeepLarge313Keep (p : ℕ) : Bool :=
  if p≤30000 then oddDeepLarge313Gate p else true

set_option maxRecDepth 12000 in
theorem five_odd_deep_large313_gate {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (supplier313 : ∃ p∈P, 313∣p+1 ∧ 15649≤p)
    (supplier499 : ∃ p∈P, 499∣p+1 ∧ 102793≤p) :
    ∀ p∈P, oddDeepLarge313Gate p=true := by
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  obtain ⟨q,hq,sup,large⟩ := supplier313
  have ne2503 : q≠2503 := by omega
  have absent2503 : 2503∉P := by
    intro mem
    exact ne2503 (unique 313 (by decide) (by decide) (by decide) q hq 2503 mem sup (by decide))
  have old := five_odd_deep_high_gate prime balance odd no2mod3 core absent2503
    (by decide +kernel) (by decide) (by decide)
    ⟨q,hq,sup,Or.inr large,fun h => (ne2503 h).elim⟩ supplier499
  have excluded : ∀ d∈oddDeepLarge313ExcludedFactors,
      d.Prime ∧ d≠2 ∧ d≠5 ∧ oddDeepHighGate 2503 d=false := by decide +kernel
  have nonunit : ∀ d∈oddDeepLarge313TrialDivisors, 1<d := by decide
  intro p hp
  simp only [oddDeepLarge313Gate,Bool.and_eq_true]
  refine ⟨⟨old p hp,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨dp,d2,d5,bad⟩ := excluded d hd
    apply decide_eq_true
    intro div
    have dmem := close d dp d2 (fun h => d5 (Finset.mem_singleton.mp h)) p hp div
    have pass := old d dmem
    rw [bad] at pass
    contradiction
  · apply List.all_eq_true.mpr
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
theorem five_odd_deep_large313_excludes {a e : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddDeepLarge313Special (fun _ => oddDeepLarge313Gate) rows = true)
    (slotCap : ∀ s∈oddFourSlots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^512)*((abundance 3*profileWeight rows 3)*
      directedRootRectangle oddDeepLarge313Keep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (a_min : 20≤a) (e_min : 512≤e)
    (core : oddFourCore⊆P)
    (supplier313 : ∃ p∈P, 313∣p+1 ∧ 15649≤p)
    (supplier499 : ∃ p∈P, 499∣p+1 ∧ 102793≤p) : False := by
  have gate := five_odd_deep_large313_gate prime balance odd no2mod3 core supplier313 supplier499
  have range := directed_profile_ranges checked
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ s.2∈oddFourCore := by decide +kernel
  have specialData : ∀ r∈oddDeepLarge313Special, r=3 ∨
      ∃ s∈oddFourSlots, s.1=r := by decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddDeepLarge313Special)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · obtain ⟨sp,s2,s5,sd,mem⟩ := slotData s hs
      have same : p=s.2 := unique s.1 sp s2 s5 p hp s.2 (core mem) (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance (fun p hp _ _ _ _ => gate p hp) special
  have keep (p : ℕ) (hp : p∈L) : oddDeepLarge313Keep p=true := by
    unfold oddDeepLarge313Keep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound (keep := oddDeepLarge313Keep) range L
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
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^512)*(∏ q∈L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) a_min)
        (coeff 5 (by norm_num) e_min) (by positivity) (by positivity)) weight_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ impossible

end Erdos1052.ForcedCore
