import research.erdos1052.FiveOddFourMissing9739Certificate
import research.erdos1052.FiveOddFour9739Next

/-! A weighted profile when the simple supplier of 9739 is at least 486949. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHigh9739Slots : List (ℕ × ℕ) := oddFourMissing9739Slots ++ [(487,9739)]

def oddFourHigh9739Special : Finset ℕ := insert 487 (insert 9739 (insert 31981 oddFourMissing9739Special))

def oddFourHigh9739Gate (p : ℕ) : Bool :=
  oddFour15991SupportGate 11 p &&
  decide ((487∣p+1 → p=9739) ∧ (31981∣p+1 → 255847≤p) ∧ (9739∣p+1 → 486949≤p))

def oddFourHigh9739Edge (r p : ℕ) : Bool :=
  oddFourHigh9739Gate p && decide p.Prime &&
  decide (∀ d∈Finset.range r, d.Prime → d≠2 → d≠5 → ¬d∣p+1)

def oddFourHigh9739Keep (p : ℕ) : Bool :=
  if p≤2400000 then oddFourHigh9739Gate p else true

theorem high9739_edge_of_gate_false {r p : ℕ} (h : oddFourHigh9739Gate p=false) :
    oddFourHigh9739Edge r p=false := by
  simp [oddFourHigh9739Edge,h]

theorem high9739_edge_of_composite {r p d : ℕ} (lo : 1<d) (hi : d<p) (div : d∣p) :
    oddFourHigh9739Edge r p=false := by
  have h : ¬p.Prime := by
    intro pr
    rcases (Nat.dvd_prime pr).mp div with one|all
    · exact Nat.lt_irrefl 1 (one ▸ lo)
    · exact Nat.lt_irrefl p (all ▸ hi)
  simp [oddFourHigh9739Edge,h]

theorem high9739_edge_of_smaller {r p d : ℕ}
    (lo : d<r) (prime : d.Prime) (d2 : d≠2) (d5 : d≠5) (div : d∣p+1) :
    oddFourHigh9739Edge r p=false := by
  have h : ¬(∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1) :=
    fun claim => claim d (Finset.mem_range.mpr lo) prime d2 d5 div
  have reject : decide (∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1)=false :=
    decide_eq_false h
  simp only [oddFourHigh9739Edge,reject,Bool.and_false]

private theorem terminal_le_of_le {q p : ℕ} (qpos : 1<q) (order : q≤p) :
    terminalFactor p ≤ terminalFactor q := by
  have hp : (1:ℚ)<p := by exact_mod_cast (qpos.trans_le order)
  have hq : (1:ℚ)<q := by exact_mod_cast qpos
  have hqp : (q:ℚ)≤p := by exact_mod_cast order
  unfold terminalFactor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxRecDepth 16000 in
theorem five_odd_four_high9739_excludes {a e t : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourHigh9739Special oddFourHigh9739Edge rows = true)
    (slotCap : ∀ s∈oddFourHigh9739Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap11677 : (934160/934158:ℚ)≤profileWeight rows 11677)
    (cap15991 : (319820/319818:ℚ)≤profileWeight rows 15991)
    (cap31981 : (255848/255846:ℚ)≤profileWeight rows 31981)
    (cap9739 : (486950/486948:ℚ)≤profileWeight rows 9739)
    (link31981 : abundance 31981*profileWeight rows 31981≤profileWeight rows 15991)
    (gap : (1+1/(2:ℚ)^103)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt 2400000 oddFourHigh9739Keep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P) (p9739 : 9739∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (ht : t∈P) (dt : 9739∣t+1) (lt : 486949≤t) : False := by
  have absent : 11∉P := fun h => no2mod3 11 h (by decide)
  obtain ⟨baseGate,aMin,floor11677,_,slotMem⟩ := five_odd_four_15991_support_data
    prime balance ares no2mod3 minimum emin four core no313 p997 p5839 source127 source997
    (by decide) (by decide) (by decide) absent
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨close,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have floor31981 (p : ℕ) (hp : p∈P) (d : 31981∣p+1) : 255847≤p := by
    have qp : Nat.Prime 31981 := by norm_num
    have mem := close 31981 qp (by decide) (by decide) p hp d
    obtain ⟨u,hu,du,lu⟩ := five_odd_four_31981_needs_supplier prime balance odd no2mod3 core fourDvd mem
    rwa [unique 31981 qp (by decide) (by decide) p hp u hu d du]
  have floor9739 (p : ℕ) (hp : p∈P) (d : 9739∣p+1) : 486949≤p := by
    rwa [unique 9739 (prime _ p9739).1 (by decide) (by decide) p hp t ht d dt]
  have gate (p : ℕ) (hp : p∈P) : oddFourHigh9739Gate p=true := by
    simp only [oddFourHigh9739Gate,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨baseGate p hp,?_,floor31981 p hp,floor9739 p hp⟩
    intro d
    exact unique 487 (by norm_num) (by decide) (by decide) p hp 9739 p9739 d (by decide)
  have keep (p : ℕ) (hp : p∈P) : oddFourHigh9739Keep p=true := by
    unfold oddFourHigh9739Keep
    split
    · exact gate p hp
    · rfl
  have permit (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (_ : r∣1+p)
      (min : ∀ d : ℕ, d.Prime → d≠2 → d≠5 → d∣1+p → r≤d) : oddFourHigh9739Edge r p=true := by
    simp only [oddFourHigh9739Edge,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨gate p hp,(prime p hp).1⟩,?_⟩
    intro d hd dp d2 d5 dd
    exact (not_le_of_gt (Finset.mem_range.mp hd)) (min d dp d2 d5 (by simpa only [Nat.add_comm 1 p] using dd))
  have range := directed_profile_ranges checked
  have slotData : ∀ s∈oddFourHigh9739Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 := by decide +kernel
  have specialData : ∀ r∈oddFourHigh9739Special, r=3 ∨ r=313 ∨ r=11677 ∨ r=15991 ∨ r=31981 ∨ r=9739 ∨
      ∃ s∈oddFourHigh9739Slots, s.1=r := by decide +kernel
  have charge (p : ℕ) (hp : 2<p) : abundance p*profileWeight rows p≤terminalFactor p := by
    rw [←charge_eq hp]
    exact mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (hr : r∈P) (sr : r∈oddFourHigh9739Special)
      (div : r∣1+p) : abundance p*profileWeight rows p≤profileWeight rows r := by
    have dp : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dp).elim
    · exact (no313 p hp dp).elim
    · have hi := floor11677 p hp dp
      exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) hi).trans
        ((show terminalFactor 934159≤934160/934158 by norm_num [terminalFactor]).trans cap11677))
    · obtain ⟨w,hw,dw,cases⟩ := five_odd_four_15991_supplier_cases prime balance no2mod3 core fourDvd hr
      have eq := unique 15991 (prime _ hr).1 (by decide) (by decide) p hp w hw dp dw
      rw [←eq] at cases
      rcases cases with rfl | hi
      · exact link31981
      · exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) hi).trans
          ((show terminalFactor 319819≤319820/319818 by norm_num [terminalFactor]).trans cap15991))
    · have hi := floor31981 p hp dp
      exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) hi).trans
        ((show terminalFactor 255847≤255848/255846 by norm_num [terminalFactor]).trans cap31981))
    · have hi := floor9739 p hp dp
      exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) hi).trans
        ((show terminalFactor 486949≤486950/486948 by norm_num [terminalFactor]).trans cap9739))
    · obtain ⟨sp,s2,s5,sd⟩ := slotData s hs
      have mem : s.2∈P := by
        rcases List.mem_append.mp hs with old|new
        · exact slotMem s old
        · simpa [List.mem_singleton.mp new] using p9739
      have same := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dp) sd
      rw [same,←eq]
      exact slotCap s hs
  exact five_directed_balance_excludes_at (by decide) checked gap prime balance aMin emin keep permit special

end Erdos1052.ForcedCore
