import research.erdos1052.FiveOddFourHigh1249Certificate
import research.erdos1052.FiveOddFourMissing1249Certificate
import research.erdos1052.FiveOddFour1249Next

/-! Weighted profiles for the small primes in the 5839 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour5839SupportSlots : List (ℕ × ℕ) := oddFourHigh1249Slots ++ [(1249,24979)]

def oddFour5839SupportSpecial : Finset ℕ :=
  {3,7,13,19,31,37,61,73,79,103,157,199,313,499,1249,5839,11677}

def oddFour5839SupportGate (missing p : ℕ) : Bool :=
  oddFour997Gate missing p &&
  decide ((61∣p+1 → p=487) ∧ (73∣p+1 → p=5839) ∧ (103∣p+1 → p=823) ∧
    (127∣p+1 → 2539≤p) ∧ (199∣p+1 → p=397) ∧
    (997∣p+1 → p=199399 ∨ 510463≤p) ∧
    (1249∣p+1 → p=24979) ∧ (5839∣p+1 → p=11677) ∧ (11677∣p+1 → 934159≤p))

def oddFour5839SupportKeep (missing p : ℕ) : Bool :=
  if p≤600000 then oddFour5839SupportGate missing p else true

private theorem terminal_le_of_le {q p : ℕ} (qpos : 1<q) (order : q≤p) :
    terminalFactor p ≤ terminalFactor q := by
  have hp : (1:ℚ)<p := by exact_mod_cast (qpos.trans_le order)
  have hq : (1:ℚ)<q := by exact_mod_cast qpos
  have hqp : (q:ℚ)≤p := by exact_mod_cast order
  unfold terminalFactor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxRecDepth 16000 in
theorem five_odd_four_5839_support_excludes {a e missing : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFour5839SupportSpecial (fun _ => oddFour5839SupportGate missing) rows = true)
    (slotCap : ∀ s∈oddFour5839SupportSlots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap11677 : (934160/934158:ℚ)≤profileWeight rows 11677)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt 600000 (oddFour5839SupportKeep missing) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P, ∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  obtain ⟨r,hr,k,shift,mod6,lo⟩ := source997
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := ⟨r,hr,⟨k,shift⟩,lo⟩
  have first := five_odd_four_997_gate prime balance odd no2mod3 core absent
    mp m2 m5 no313 p997 source997'
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨p11677,u,hu,du,lu⟩ := five_odd_four_997_forces_11677_after_5839 prime balance
    odd no2mod3 minimum emin fourDvd core no313 p997 p5839 source997'
  have source73 : ∃ p∈P,73∣p+1 ∧ 1459≤p := ⟨5839,p5839,by decide,by decide⟩
  have supplier997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p :=
    ⟨r,hr,k,shift,mod6,lo⟩
  have p1249 := five_odd_four_997_forces_1249 prime balance odd no2mod3 minimum emin
    four core no313 p997 source73 source127 supplier997
  obtain ⟨t,ht,dt,lt⟩ := five_odd_four_1249_needs_supplier prime balance odd no2mod3 four core p1249
  have eqt := five_odd_four_997_supplies_1249_by_24979_after_5839 prime balance odd no2mod3
    minimum emin four core no313 p997 p5839 source127 supplier997 ht dt lt
  have p24979 : 24979∈P := eqt ▸ ht
  have floor := five_odd_four_997_floor133597 prime balance odd no2mod3 minimum emin
    core no313 p997 hr shift mod6 lo
  have choices := five_odd_four_997_supplier_cases prime balance no2mod3 core hr floor shift mod6
  have forced := five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin four
    core no313 p997 source997'
  have p397 := (forced 397 (by decide)).1
  have p487 := (forced 487 (by decide)).1
  have p823 := (forced 823 (by decide)).1
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  obtain ⟨v,hv,dv,lv⟩ := source127
  have floor11677 (p : ℕ) (hp : p∈P) (d : 11677∣p+1) : 934159≤p := by
    rwa [unique 11677 (prime _ p11677).1 (by decide) (by decide) p hp u hu d du]
  have gate (p : ℕ) (hp : p∈P) : oddFour5839SupportGate missing p=true := by
    simp only [oddFour5839SupportGate,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨first p hp,?_,?_,?_,?_,?_,?_,?_,?_,floor11677 p hp⟩
    · exact fun d => unique 61 (by decide) (by decide) (by decide) p hp 487 p487 d (by decide)
    · exact fun d => unique 73 (by decide) (by decide) (by decide) p hp 5839 p5839 d (by decide)
    · exact fun d => unique 103 (by decide) (by decide) (by decide) p hp 823 p823 d (by decide)
    · intro d
      rwa [unique 127 (by decide) (by decide) (by decide) p hp v hv d dv]
    · exact fun d => unique 199 (by decide) (by decide) (by decide) p hp 397 p397 d (by decide)
    · intro d
      rwa [unique 997 (by decide +kernel) (by decide) (by decide) p hp r hr d ⟨k,shift⟩]
    · exact fun d => (unique 1249 (prime _ p1249).1 (by decide) (by decide) p hp t ht d dt).trans eqt
    · exact fun d => unique 5839 (prime _ p5839).1 (by decide) (by decide) p hp 11677 p11677 d (by decide)
  have range := directed_profile_ranges checked
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFour5839SupportSlots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ (s.2∈oddFourCore ∨ s.2=997 ∨ s.2=397 ∨ s.2=487 ∨ s.2=823 ∨
        s.2=5839 ∨ s.2=11677 ∨ s.2=24979) := by decide +kernel
  have specialData : ∀ r∈oddFour5839SupportSpecial, r=3 ∨ r=313 ∨ r=11677 ∨
      ∃ s∈oddFour5839SupportSlots, s.1=r := by decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFour5839SupportSpecial)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · have high := floor11677 p hp dr
      calc
        abundance p*profileWeight rows p ≤ abundance p*potential p :=
          mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
        _ = terminalFactor p := charge_eq (by omega)
        _ ≤ terminalFactor 934159 := terminal_le_of_le (by decide) high
        _ = 934160/934158 := by norm_num [terminalFactor]
        _ ≤ profileWeight rows 11677 := cap11677
    · obtain ⟨sp,s2,s5,sd,sm⟩ := slotData s hs
      have mem : s.2∈P := by
        rcases sm with h|h|h|h|h|h|h|h
        · exact core h
        · exact h.symm ▸ p997
        · exact h.symm ▸ p397
        · exact h.symm ▸ p487
        · exact h.symm ▸ p823
        · exact h.symm ▸ p5839
        · exact h.symm ▸ p11677
        · exact h.symm ▸ p24979
      have same := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance (fun p hp _ _ _ _ => gate p hp) special
  have keep (p : ℕ) (hp : p∈L) : (oddFour5839SupportKeep missing) p=true := by
    unfold oddFour5839SupportKeep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound_at (keep := (oddFour5839SupportKeep missing)) 600000 (by decide) range L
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
