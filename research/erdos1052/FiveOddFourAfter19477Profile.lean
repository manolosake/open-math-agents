import research.erdos1052.FiveOddFourHigh9739Certificate

/-! A weighted profile after 19477 is known to be the simple supplier of 9739. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourAfter19477Slots : List (ℕ × ℕ) := oddFourHigh9739Slots ++ [(9739,19477)]

def oddFourAfter19477Special : Finset ℕ := insert 19477 (insert 38953 oddFourHigh9739Special)

def oddFourAfter19477Gate (missing p : ℕ) : Bool :=
  oddFour15991SupportGate missing p &&
  decide ((487∣p+1 → p=9739) ∧ (9739∣p+1 → p=19477) ∧ (19477∣p+1 → 38953≤p))

def oddFourAfter19477Edge (missing r p : ℕ) : Bool :=
  oddFourAfter19477Gate missing p && decide p.Prime &&
  decide (∀ d∈Finset.range r, d.Prime → d≠2 → d≠5 → ¬d∣p+1)

def oddFourAfter19477Keep (missing cut p : ℕ) : Bool :=
  if p≤cut then oddFourAfter19477Gate missing p else true

theorem after19477_edge_of_gate_false {missing r p : ℕ} (h : oddFourAfter19477Gate missing p=false) :
    oddFourAfter19477Edge missing r p=false := by
  simp [oddFourAfter19477Edge,h]

theorem after19477_edge_of_composite {missing r p d : ℕ} (lo : 1<d) (hi : d<p) (div : d∣p) :
    oddFourAfter19477Edge missing r p=false := by
  have h : ¬p.Prime := by
    intro pr
    rcases (Nat.dvd_prime pr).mp div with one|all
    · exact Nat.lt_irrefl 1 (one ▸ lo)
    · exact Nat.lt_irrefl p (all ▸ hi)
  simp [oddFourAfter19477Edge,h]

theorem after19477_edge_of_smaller {missing r p d : ℕ}
    (lo : d<r) (prime : d.Prime) (d2 : d≠2) (d5 : d≠5) (div : d∣p+1) :
    oddFourAfter19477Edge missing r p=false := by
  have h : ¬(∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1) :=
    fun claim => claim d (Finset.mem_range.mpr lo) prime d2 d5 div
  simp only [oddFourAfter19477Edge,decide_eq_false h,Bool.and_false]

private theorem terminal_le_of_le {q p : ℕ} (qpos : 1<q) (order : q≤p) :
    terminalFactor p ≤ terminalFactor q := by
  have hp : (1:ℚ)<p := by exact_mod_cast (qpos.trans_le order)
  have hq : (1:ℚ)<q := by exact_mod_cast qpos
  have hqp : (q:ℚ)≤p := by exact_mod_cast order
  unfold terminalFactor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxRecDepth 16000 in
theorem five_odd_four_after_19477_excludes_with {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {keep : ℕ → Bool}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special edge rows = true)
    (slotCap : ∀ s∈oddFourAfter19477Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap11677 : (934160/934158:ℚ)≤profileWeight rows 11677)
    (cap15991 : (319820/319818:ℚ)≤profileWeight rows 15991)
    (cap31981 : (255848/255846:ℚ)≤profileWeight rows 31981)
    (link31981 : abundance 31981*profileWeight rows 31981≤profileWeight rows 15991)
    (cap19477 : (389540/389538:ℚ)≤profileWeight rows 19477)
    (cap38953 : (8491754/8491752:ℚ)≤profileWeight rows 38953)
    (link38953 : abundance 38953*profileWeight rows 38953≤profileWeight rows 19477)
    (gap : (1+1/(2:ℚ)^103)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut keep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (keepFromBase : ∀ p∈P, oddFourAfter19477Gate missing p=true → keep p=true)
    (permitFromBase : ∀ p∈P, ∀ r∈P, r∣1+p →
      (∀ d : ℕ, d.Prime → d≠2 → d≠5 → d∣1+p → r≤d) →
      oddFourAfter19477Gate missing p=true → edge r p=true)
    (chargeExtra : ∀ p∈P, ∀ r∈P, r∈special → r∉oddFourAfter19477Special → r∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows r) : False := by
  obtain ⟨baseGate,aMin,floor11677,_,baseMem⟩ := five_odd_four_15991_support_data
    prime balance ares no2mod3 minimum emin four core no313 p997 p5839 source127 source997 mp m2 m5 absent
  have p9739 := five_odd_four_997_forces_9739_after_5839 prime balance ares no2mod3 minimum emin
    four core no313 p997 p5839 source127 source997
  obtain ⟨p19477,occupied9739⟩ := five_odd_four_997_supplies_9739_by_19477_after_5839
    prime balance ares no2mod3 minimum emin four core no313 p997 p5839 source127 source997
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  obtain ⟨u,hu,du,cases19477⟩ :=
    five_odd_four_19477_supplier_cases prime balance odd fourDvd no2mod3 core p19477
  have floor19477 (p : ℕ) (hp : p∈P) (d : 19477∣p+1) : 38953≤p := by
    have eq := unique 19477 (prime _ p19477).1 (by decide) (by decide) p hp u hu d du
    rcases cases19477 with first | large <;> omega
  have gate (p : ℕ) (hp : p∈P) : oddFourAfter19477Gate missing p=true := by
    simp only [oddFourAfter19477Gate,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨baseGate p hp,?_,occupied9739 p hp,floor19477 p hp⟩
    intro d
    exact unique 487 (by norm_num) (by decide) (by decide) p hp 9739 p9739 d (by decide)
  have range := directed_profile_ranges checked
  have earlierSlots : ∀ s∈oddFourHigh9739Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 := by decide +kernel
  have slotData : ∀ s∈oddFourAfter19477Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 := by
    intro s hs
    rcases List.mem_append.mp hs with earlier | added
    · exact earlierSlots s earlier
    · rw [List.mem_singleton.mp added]
      exact ⟨(prime _ p9739).1,by decide,by decide,by decide⟩
  have specialData : ∀ r∈oddFourAfter19477Special,
      r=3 ∨ r=313 ∨ r=11677 ∨ r=15991 ∨ r=31981 ∨ r=19477 ∨ r=38953 ∨
      ∃ s∈oddFourAfter19477Slots, s.1=r := by decide +kernel
  have chargeAt {q p r : ℕ} (qmin : 2<q) (lo : q≤p) (cap : terminalFactor q≤profileWeight rows r) :
      abundance p*profileWeight rows p≤profileWeight rows r := by
    calc
      _ ≤ abundance p*potential p :=
        mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
      _ = terminalFactor p := charge_eq (qmin.trans_le lo)
      _ ≤ terminalFactor q := terminal_le_of_le (by omega) lo
      _ ≤ _ := cap
  have chargeSpecial (p : ℕ) (hp : p∈P) (r : ℕ) (hr : r∈P) (sr : r∈special)
      (div : r∣1+p) : abundance p*profileWeight rows p≤profileWeight rows r := by
    have dp : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases base : r∈oddFourAfter19477Special
    swap
    · exact chargeExtra p hp r hr sr base div
    rcases specialData r base with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dp).elim
    · exact (no313 p hp dp).elim
    · exact chargeAt (by decide) (floor11677 p hp dp) ((show terminalFactor 934159≤934160/934158 by norm_num [terminalFactor]).trans cap11677)
    · obtain ⟨w,hw,dw,cases⟩ := five_odd_four_15991_supplier_cases prime balance no2mod3 core fourDvd hr
      have eq := unique 15991 (prime _ hr).1 (by decide) (by decide) p hp w hw dp dw
      rw [←eq] at cases
      rcases cases with rfl | hi
      · exact link31981
      · exact chargeAt (by decide) hi ((show terminalFactor 319819≤319820/319818 by norm_num [terminalFactor]).trans cap15991)
    · obtain ⟨w,hw,dw,lo⟩ := five_odd_four_31981_needs_supplier prime balance odd no2mod3 core fourDvd hr
      have eq := unique 31981 (prime _ hr).1 (by decide) (by decide) p hp w hw dp dw
      exact chargeAt (q:=255847) (by decide) (eq.symm ▸ lo)
        ((show terminalFactor 255847≤255848/255846 by norm_num [terminalFactor]).trans cap31981)
    · obtain ⟨w,hw,dw,cases⟩ := five_odd_four_19477_supplier_cases prime balance odd fourDvd no2mod3 core hr
      have eq := unique 19477 (prime _ hr).1 (by decide) (by decide) p hp w hw dp dw
      rw [←eq] at cases
      rcases cases with rfl | hi
      · exact link38953
      · exact chargeAt (by decide) hi ((show terminalFactor 389539≤389540/389538 by norm_num [terminalFactor]).trans cap19477)
    · obtain ⟨w,hw,dw,lo⟩ := five_odd_four_38953_needs_supplier prime balance odd e3 no2mod3 core hr
      have eq := unique 38953 (prime _ hr).1 (by decide) (by decide) p hp w hw dp dw
      exact chargeAt (q:=8491753) (by decide) (eq.symm ▸ lo)
        ((show terminalFactor 8491753≤8491754/8491752 by norm_num [terminalFactor]).trans cap38953)
    · obtain ⟨sp,s2,s5,sd⟩ := slotData s hs
      have mem : s.2∈P := by
        rcases List.mem_append.mp hs with earlier|last
        · rcases List.mem_append.mp earlier with base|second
          · exact baseMem s base
          · simpa [List.mem_singleton.mp second] using p9739
        · simpa [List.mem_singleton.mp last] using p19477
      have same := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dp) sd
      rw [same,←eq]
      exact slotCap s hs
  exact five_directed_balance_excludes_at cutMin checked gap prime balance aMin emin
    (fun p hp => keepFromBase p hp (gate p hp))
    (fun p hp r hr div min => permitFromBase p hp r hr div min (gate p hp)) chargeSpecial

set_option maxRecDepth 16000 in
theorem five_odd_four_after_19477_excludes {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourAfter19477Special (oddFourAfter19477Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourAfter19477Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap11677 : (934160/934158:ℚ)≤profileWeight rows 11677)
    (cap15991 : (319820/319818:ℚ)≤profileWeight rows 15991)
    (cap31981 : (255848/255846:ℚ)≤profileWeight rows 31981)
    (link31981 : abundance 31981*profileWeight rows 31981≤profileWeight rows 15991)
    (cap19477 : (389540/389538:ℚ)≤profileWeight rows 19477)
    (cap38953 : (8491754/8491752:ℚ)≤profileWeight rows 38953)
    (link38953 : abundance 38953*profileWeight rows 38953≤profileWeight rows 19477)
    (gap : (1+1/(2:ℚ)^103)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourAfter19477Keep missing cut) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  apply five_odd_four_after_19477_excludes_with cutMin checked slotCap cap11677 cap15991 cap31981
    link31981 cap19477 cap38953 link38953 gap prime balance ares no2mod3 minimum emin four e3 core
    no313 p997 p5839 source127 source997 mp m2 m5 absent
  · intro p _ h
    unfold oddFourAfter19477Keep
    split
    · exact h
    · rfl
  · intro p hp r _ _ min h
    simp only [oddFourAfter19477Edge,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨h,(prime p hp).1⟩,?_⟩
    intro d hd dp d2 d5 dd
    exact (not_le_of_gt (Finset.mem_range.mp hd)) (min d dp d2 d5 (by simpa only [Nat.add_comm 1 p] using dd))
  · intro _ _ _ _ yes no _
    exact (no yes).elim

end Erdos1052.ForcedCore
