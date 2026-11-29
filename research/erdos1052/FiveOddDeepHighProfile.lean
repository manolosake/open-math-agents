import research.erdos1052.FiveOddFourHighProfile
import research.erdos1052.FiveOddDeepUnseededPrimes

/-! Directed abundancy bounds in the deep fifth-power case with a large supplier of 499. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one B_anti)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddDeepHighGate (missing p : ℕ) : Bool :=
  decide ((p=3 ∨ p%3=1) ∧ (85<p ∨ p∈oddFourCore) ∧ p≠missing ∧
    ¬3∣p+1 ∧ ¬missing∣p+1 ∧
    (313∣p+1 → p=2503 ∨ 15649≤p) ∧ (2503∣p+1 → 20023≤p) ∧
    (499∣p+1 → 102793≤p)) &&
  oddFourSlots.all (fun s => decide (p=s.2 ∨ ¬s.1∣p+1)) &&
  (oddFourTrialDivisors ++ oddFourHighTrialDivisors).all (fun d => decide (p≤d ∨ ¬d∣p))

def oddDeepHighKeep (missing p : ℕ) : Bool :=
  if p≤30000 then oddDeepHighGate missing p else true

set_option maxRecDepth 10000 in
theorem five_odd_deep_high_gate {a e missing : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (supplier313 : ∃ r∈P, 313∣r+1 ∧ (r=2503 ∨ 15649≤r) ∧
      (r=2503 → ∃ t∈P, 2503∣t+1 ∧ 20023≤t))
    (supplier499 : ∃ r∈P, 499∣r+1 ∧ 102793≤r) :
    ∀ p∈P, oddDeepHighGate missing p=true := by
  obtain ⟨close,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have single5 {c : ℕ} (v : c≠5) : c∉({5}:Finset ℕ) := fun t => v (Finset.mem_singleton.mp t)
  have slots : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1≠5 ∧ s.1∣s.2+1 ∧ s.2∈oddFourCore :=
    by decide +kernel
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have floor499 := (five_odd_deep_high499_absent997 prime balance supplier499).1
  obtain ⟨q,hq,dq,qalt,follow⟩ := supplier313
  have floor313 (p : ℕ) (hp : p∈P) (d : 313∣p+1) : p=2503 ∨ 15649≤p := by
    rwa [unique 313 (by decide) (by decide) (by decide) p hp q hq d dq]
  have floor2503 (p : ℕ) (hp : p∈P) (d : 2503∣p+1) : 20023≤p := by
    have h2503 : 2503∈P := close 2503 (by decide +kernel) (by decide) (by decide) p hp d
    have eq := unique 313 (by decide) (by decide) (by decide) q hq 2503 h2503 dq (by decide)
    obtain ⟨t,ht,dt,low⟩ := follow eq
    rwa [unique 2503 (by decide +kernel) (by decide) (by decide) p hp t ht d dt]
  intro p hp
  have small : 85<p ∨ p∈oddFourCore := by
    by_cases le : p≤85
    · exact Or.inr ((five_odd_core_small_primes balance core p le).mp hp)
    · exact Or.inl (by omega)
  have mod3 : p=3 ∨ p%3=1 := by
    by_cases same : p=3
    · exact Or.inl same
    have nz : p%3≠0 := fun h => same
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp).1).mp (Nat.dvd_of_mod_eq_zero h)).symm)
    have h := no2mod3 p hp
    exact Or.inr (by omega)
  have notShift : ¬missing∣p+1 := fun d => absent (close missing mp m2 (single5 m5) p hp d)
  simp only [oddDeepHighGate,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨mod3,small,fun h => absent (h ▸ hp),no3 p hp,notShift,
    floor313 p hp,floor2503 p hp,floor499 p hp⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨sp,s2,s5,div,mem⟩ := slots s hs
    apply decide_eq_true
    refine or_iff_not_imp_right.mpr fun d => ?_
    exact unique s.1 sp s2 (single5 s5) p hp s.2 (core mem) (by simpa using d) div
  · have nonunit : ∀ d∈oddFourTrialDivisors ++ oddFourHighTrialDivisors, 1<d := by decide +kernel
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

set_option maxRecDepth 12000 in
theorem five_odd_deep_high_excludes_missing {a e missing : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourHighSpecial (fun _ => oddDeepHighGate missing) rows = true)
    (high499 : terminalFactor 102793≤profileWeight rows 499)
    (high313 : terminalFactor 15649≤profileWeight rows 313)
    (small313 : abundance 2503*profileWeight rows 2503≤profileWeight rows 313)
    (slotCap : ∀ s∈oddFourSlots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^512)*((abundance 3*profileWeight rows 3)*
      directedRootRectangle (oddDeepHighKeep missing) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2) (a_min : 20≤a) (e_min : 512≤e)
    (core : oddFourCore⊆P) (absent : missing∉P) (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5)
    (supplier313 : ∃ r∈P, 313∣r+1 ∧ (r=2503 ∨ 15649≤r) ∧
      (r=2503 → ∃ t∈P, 2503∣t+1 ∧ 20023≤t))
    (supplier499 : ∃ r∈P, 499∣r+1 ∧ 102793≤r) : False := by
  have gate := five_odd_deep_high_gate prime balance odd no2mod3 core absent mp m2 m5 supplier313 supplier499
  have range := directed_profile_ranges checked
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ s.2∈oddFourCore := by decide +kernel
  have specialData : ∀ r∈oddFourHighSpecial, r=3 ∨ r=313 ∨ r=499 ∨
      ∃ s∈oddFourSlots, s.1=r := by decide +kernel
  have capOfFloor (p lower : ℕ) (pp : 2<p) (hlo : 2≤lower) (h : lower≤p) :
      abundance p*profileWeight rows p ≤ terminalFactor lower := by
    calc
      _ ≤ abundance p*potential p :=
        mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
      _ = terminalFactor p := charge_eq pp
      _ ≤ terminalFactor lower := B_anti hlo h
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFourHighSpecial)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · obtain ⟨q,hq,qd,alt,_⟩ := supplier313
      have same := unique 313 (by decide) (by decide) (by decide) p hp q hq dr qd
      rw [←same] at alt
      rcases alt with rfl|h
      · exact small313
      · exact (capOfFloor p 15649 (by omega) (by decide) h).trans high313
    · have h := (five_odd_deep_high499_absent997 prime balance supplier499).1 p hp dr
      exact (capOfFloor p 102793 (by omega) (by decide) h).trans high499
    · obtain ⟨sp,s2,s5,sd,mem⟩ := slotData s hs
      have same : p=s.2 := unique s.1 sp s2 s5 p hp s.2 (core mem) (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance (fun p hp _ _ _ _ => gate p hp) special
  have keep (p : ℕ) (hp : p∈L) : oddDeepHighKeep missing p=true := by
    unfold oddDeepHighKeep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound (keep := oddDeepHighKeep missing) range L
    (fun p hp => prime p (sub hp)) keep leaves
  have weight_pos : 0 ≤ ∏ q∈L, abundance q*profileWeight rows q :=
    Finset.prod_nonneg fun q _ => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds range q).1)
  have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have inequality : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^512)*(∏ q∈L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) a_min)
        (coeff 5 (by norm_num) e_min) (by positivity) (by positivity)) weight_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ inequality

end Erdos1052.ForcedCore
