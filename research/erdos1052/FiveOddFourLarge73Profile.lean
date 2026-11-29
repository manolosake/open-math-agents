import research.erdos1052.FiveOddFour997Profile
import research.erdos1052.FiveOddFour73Suppliers

/-! A weighted profile for the case where the simple supplier of 73 is at least 9343. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourLarge73Gate (p : ℕ) : Bool :=
  oddFour997Gate 11 p && decide (73∣p+1 → 9343≤p)

def oddFourLarge73Keep (p : ℕ) : Bool :=
  if p≤600000 then oddFourLarge73Gate p else true

def oddFourLarge73Special : Finset ℕ := insert 73 (insert 9343 oddFour997Special)

private theorem terminal_le_of_le {q p : ℕ} (qpos : 1<q) (order : q≤p) :
    terminalFactor p ≤ terminalFactor q := by
  have hp : (1:ℚ)<p := by exact_mod_cast (qpos.trans_le order)
  have hq : (1:ℚ)<q := by exact_mod_cast qpos
  have hqp : (q:ℚ)≤p := by exact_mod_cast order
  unfold terminalFactor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxRecDepth 16000 in
theorem five_odd_four_large73_excludes {a e : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourLarge73Special (fun _ => oddFourLarge73Gate) rows = true)
    (slotCap : ∀ s∈oddFour997Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap73 : (500059/500000:ℚ)≤profileWeight rows 73)
    (cap9343 : (186860/186858:ℚ)≤profileWeight rows 9343)
    (link9343 : abundance 9343*profileWeight rows 9343≤profileWeight rows 73)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt 600000 oddFourLarge73Keep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : 4∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1) (p997 : 997∈P)
    (source73 : ∃ p∈P, 73∣p+1 ∧ 9343≤p)
    (source997 : ∃ p∈P, 997∣p+1 ∧ 121633≤p) : False := by
  have absent : 11∉P := fun h => no2mod3 11 h (by decide)
  have first := five_odd_four_997_gate prime balance odd no2mod3 core absent
    (by decide) (by decide) (by decide) no313 p997 source997
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  obtain ⟨s,hs,ds,ls⟩ := source73
  have floor73 (p : ℕ) (hp : p∈P) (d : 73∣p+1) : 9343≤p := by
    rwa [unique 73 (by decide) (by decide) (by decide) p hp s hs d ds]
  have gate (p : ℕ) (hp : p∈P) : oddFourLarge73Gate p=true := by
    simp only [oddFourLarge73Gate,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨first p hp,floor73 p hp⟩
  have range := directed_profile_ranges checked
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFour997Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ (s.2∈oddFourCore ∨ s.2=997) := by decide +kernel
  have specialData : ∀ r∈oddFourLarge73Special, r=3 ∨ r=313 ∨ r=73 ∨ r=9343 ∨
      ∃ s∈oddFour997Slots, s.1=r := by decide +kernel
  have charge (p : ℕ) (hp : 2<p) : abundance p*profileWeight rows p ≤ terminalFactor p := by
    rw [←charge_eq hp]
    exact mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (hr : r∈P) (sr : r∈oddFourLarge73Special)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · have floor := floor73 p hp dr
      rcases five_odd_four_73_supplier_cases prime balance no2mod3 core hp dr (by omega) with first|second|rfl|big
      · omega
      · omega
      · exact link9343
      · exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) big).trans
          ((show terminalFactor 18541≤500059/500000 by norm_num [terminalFactor]).trans cap73))
    · obtain ⟨q,hq,dq,lq⟩ := five_odd_four_9343_needs_supplier prime balance no2mod3 four hr
      have same := unique 9343 (prime _ hr).1 (by decide) (by decide) p hp q hq dr dq
      have lo : 186859≤p := same.symm ▸ lq
      exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) lo).trans
        ((by norm_num [terminalFactor] : terminalFactor 186859≤186860/186858).trans cap9343))
    · obtain ⟨sp,s2,s5,sd,sm⟩ := slotData s hs
      have mem : s.2∈P := sm.elim (fun h => core h) (fun h => h.symm ▸ p997)
      have same := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance (fun p hp _ _ _ _ => gate p hp) special
  have keep (p : ℕ) (hp : p∈L) : oddFourLarge73Keep p=true := by
    unfold oddFourLarge73Keep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound_at (keep := oddFourLarge73Keep) 600000 (by decide) range L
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
