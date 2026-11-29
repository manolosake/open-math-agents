import research.erdos1052.FiveOddFour997Profile

/-! A weighted profile when 5839 supplies 73 and itself has a large supplier. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHigh5839Slots : List (ℕ × ℕ) := oddFour997Slots ++ [(73,5839)]

def oddFourHigh5839Gate (p : ℕ) : Bool :=
  oddFour997Gate 11 p && decide ((73∣p+1 → p=5839) ∧ (5839∣p+1 → 467119≤p))

def oddFourHigh5839Keep (p : ℕ) : Bool :=
  if p≤3600000 then oddFourHigh5839Gate p else true

def oddFourHigh5839Special : Finset ℕ := insert 73 (insert 5839 oddFour997Special)

private theorem terminal_le_of_le {q p : ℕ} (qpos : 1<q) (order : q≤p) :
    terminalFactor p ≤ terminalFactor q := by
  have hp : (1:ℚ)<p := by exact_mod_cast (qpos.trans_le order)
  have hq : (1:ℚ)<q := by exact_mod_cast qpos
  have hqp : (q:ℚ)≤p := by exact_mod_cast order
  unfold terminalFactor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxRecDepth 16000 in
theorem five_odd_four_high5839_excludes {a e : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourHigh5839Special (fun _ => oddFourHigh5839Gate) rows = true)
    (slotCap : ∀ s∈oddFourHigh5839Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap5839 : (467120/467118:ℚ)≤profileWeight rows 5839)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt 3600000 oddFourHigh5839Keep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1) (p997 : 997∈P) (p5839 : 5839∈P)
    (source5839 : ∃ p∈P, 5839∣p+1 ∧ 467119≤p)
    (source997 : ∃ p∈P, 997∣p+1 ∧ 121633≤p) : False := by
  have absent : 11∉P := fun h => no2mod3 11 h (by decide)
  have first := five_odd_four_997_gate prime balance odd no2mod3 core absent
    (by decide) (by decide) (by decide) no313 p997 source997
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  obtain ⟨s,hs,ds,ls⟩ := source5839
  have floor5839 (p : ℕ) (hp : p∈P) (d : 5839∣p+1) : 467119≤p := by
    rwa [unique 5839 (prime _ p5839).1 (by decide) (by decide) p hp s hs d ds]
  have gate (p : ℕ) (hp : p∈P) : oddFourHigh5839Gate p=true := by
    simp only [oddFourHigh5839Gate,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨first p hp,fun d => unique 73 (by decide) (by decide) (by decide)
      p hp 5839 p5839 d (by decide),floor5839 p hp⟩
  have range := directed_profile_ranges checked
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourHigh5839Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ (s.2∈oddFourCore ∨ s.2=997 ∨ s.2=5839) := by decide +kernel
  have specialData : ∀ r∈oddFourHigh5839Special, r=3 ∨ r=313 ∨ r=5839 ∨
      ∃ s∈oddFourHigh5839Slots, s.1=r := by decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFourHigh5839Special)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · have high := floor5839 p hp dr
      calc
        abundance p*profileWeight rows p ≤ abundance p*potential p :=
          mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
        _ = terminalFactor p := charge_eq (by omega)
        _ ≤ terminalFactor 467119 := terminal_le_of_le (by decide) high
        _ = 467120/467118 := by norm_num [terminalFactor]
        _ ≤ profileWeight rows 5839 := cap5839
    · obtain ⟨sp,s2,s5,sd,sm⟩ := slotData s hs
      have mem : s.2∈P := by
        rcases sm with h|h|h
        · exact core h
        · exact h.symm ▸ p997
        · exact h.symm ▸ p5839
      have same := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance (fun p hp _ _ _ _ => gate p hp) special
  have keep (p : ℕ) (hp : p∈L) : oddFourHigh5839Keep p=true := by
    unfold oddFourHigh5839Keep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound_at (keep := oddFourHigh5839Keep) 3600000 (by decide) range L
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
