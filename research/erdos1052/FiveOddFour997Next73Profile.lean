import research.erdos1052.FiveOddFour997Profile

/-! A weighted profile when 29112253 occupies the shifts of both 73 and 199399. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourNext73Slots : List (ℕ × ℕ) :=
  oddFour997Slots ++ [(73,29112253),(997,199399),(199399,29112253)]

def oddFourNext73Special : Finset ℕ := {3,7,13,19,31,37,73,79,157,313,499,997,199399}

def oddFourNext73Gate (p : ℕ) : Bool :=
  oddFour997Gate 11 p && decide ((73∣p+1 → p=29112253) ∧
    (997∣p+1 → p=199399) ∧ (199399∣p+1 → p=29112253))

def oddFourNext73Keep (p : ℕ) : Bool :=
  if p≤30000 then oddFourNext73Gate p else true

theorem five_odd_four_997_next73_gate {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (p199399 : 199399∈P) (p29112253 : 29112253∈P) :
    ∀ p∈P, oddFourNext73Gate p=true := by
  have absent : 11∉P := fun h => no2mod3 11 h (by decide)
  have supplier : ∃ p∈P, 997∣p+1 ∧ 121633≤p :=
    ⟨199399,p199399,by decide,by decide⟩
  have first := five_odd_four_997_gate prime balance odd no2mod3 core absent
    (by decide) (by decide) (by decide) no313 p997 supplier
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  intro p hp
  simp only [oddFourNext73Gate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨first p hp,
    fun d => unique 73 (by decide) (by decide) (by decide) p hp 29112253 p29112253 d (by decide),
    fun d => unique 997 (by decide +kernel) (by decide) (by decide) p hp 199399 p199399 d (by decide),
    fun d => unique 199399 (by norm_num) (by decide) (by decide) p hp 29112253 p29112253 d (by decide)⟩

set_option maxRecDepth 12000 in
theorem five_odd_four_997_next73_excludes {a e : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourNext73Special (fun _ => oddFourNext73Gate) rows = true)
    (slotCap : ∀ s∈oddFourNext73Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangle (oddFourNext73Keep) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (p199399 : 199399∈P) (p29112253 : 29112253∈P) : False := by
  have gate := five_odd_four_997_next73_gate prime balance odd no2mod3 core no313 p997 p199399 p29112253
  have range := directed_profile_ranges checked
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourNext73Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ (s.2∈oddFourCore ∨ s.2=997 ∨ s.2=199399 ∨ s.2=29112253) := by
    intro s hs
    rcases List.mem_append.mp hs with original|extra
    · have data : ∀ s∈oddFour997Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
          s.1∣s.2+1 ∧ (s.2∈oddFourCore ∨ s.2=997) := by decide +kernel
      obtain ⟨pr,two,five,div,m⟩ := data s original
      exact ⟨pr,two,five,div,m.imp_right Or.inl⟩
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at extra
      rcases extra with rfl|rfl|rfl
      · exact ⟨by decide,by decide,by decide,by decide,Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨by decide,by decide,by decide,by decide,Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨(prime _ p199399).1,by decide,by decide,by decide,Or.inr (Or.inr (Or.inr rfl))⟩
  have specialData : ∀ r∈oddFourNext73Special, r=3 ∨ r=313 ∨
      ∃ s∈oddFourNext73Slots, s.1=r := by decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFourNext73Special)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · obtain ⟨sp,s2,s5,sd,whereMem⟩ := slotData s hs
      have mem : s.2∈P := by
        rcases whereMem with h|h|h|h
        · exact core h
        · exact h.symm ▸ p997
        · exact h.symm ▸ p199399
        · exact h.symm ▸ p29112253
      have same : p=s.2 := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance (fun p hp _ _ _ _ => gate p hp) special
  have keep (p : ℕ) (hp : p∈L) : oddFourNext73Keep p=true := by
    unfold oddFourNext73Keep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound (keep := oddFourNext73Keep) range L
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
