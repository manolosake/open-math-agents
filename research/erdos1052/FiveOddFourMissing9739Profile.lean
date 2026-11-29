import research.erdos1052.FiveOddFourHigh1999Certificate
import research.erdos1052.FiveOddFour15991Next

/-! A weighted profile testing whether 9739 can be absent after 5839 is forced. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourMissing9739Slots : List (ℕ × ℕ) :=
  oddFour5839SupportSlots ++ [(127,2539),(1279,2557),(2539,5077),(2557,5113),(1999,15991)]

def oddFourMissing9739Special : Finset ℕ :=
  {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499,1249,1279,
    1999,2539,2557,5839,11677,15991}

def oddFour15991SupportGate (missing p : ℕ) : Bool :=
  oddFour5839SupportGate missing p &&
  decide ((127∣p+1 → p=2539) ∧ (1279∣p+1 → p=2557) ∧
    (2539∣p+1 → p=5077) ∧ (2557∣p+1 → p=5113) ∧ (1999∣p+1 → p=15991) ∧ (15991∣p+1 → 31981≤p)) &&
  (!oddFourMissing1249Factors.contains p) &&
  oddFourMissing1249Factors.all (fun d => decide (¬d∣p+1)) &&
  oddFourMissing1249SquarePrimes.all (fun d => decide (¬d*d∣p+1))

def oddFourMissing9739Gate (p : ℕ) : Bool := oddFour15991SupportGate 9739 p

def oddFourMissing9739Edge (r p : ℕ) : Bool :=
  oddFourMissing9739Gate p && decide p.Prime &&
  decide (∀ d∈Finset.range r, d.Prime → d≠2 → d≠5 → ¬d∣p+1)

def oddFourMissing9739Keep (p : ℕ) : Bool :=
  if p≤1200000 then oddFourMissing9739Gate p else true

theorem missing9739_edge_of_gate_false {r p : ℕ} (h : oddFourMissing9739Gate p=false) :
    oddFourMissing9739Edge r p=false := by
  simp [oddFourMissing9739Edge,h]

theorem missing9739_edge_of_composite {r p d : ℕ} (lo : 1<d) (hi : d<p) (div : d∣p) :
    oddFourMissing9739Edge r p=false := by
  have h : ¬p.Prime := by
    intro pr
    rcases (Nat.dvd_prime pr).mp div with one|all
    · exact Nat.lt_irrefl 1 (one ▸ lo)
    · exact Nat.lt_irrefl p (all ▸ hi)
  simp [oddFourMissing9739Edge,h]

theorem missing9739_edge_of_smaller {r p d : ℕ}
    (lo : d<r) (prime : d.Prime) (d2 : d≠2) (d5 : d≠5) (div : d∣p+1) :
    oddFourMissing9739Edge r p=false := by
  have h : ¬(∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1) :=
    fun claim => claim d (Finset.mem_range.mpr lo) prime d2 d5 div
  have reject : decide (∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1)=false :=
    decide_eq_false h
  simp only [oddFourMissing9739Edge,reject,Bool.and_false]

private theorem terminal_le_of_le {q p : ℕ} (qpos : 1<q) (order : q≤p) :
    terminalFactor p ≤ terminalFactor q := by
  have hp : (1:ℚ)<p := by exact_mod_cast (qpos.trans_le order)
  have hq : (1:ℚ)<q := by exact_mod_cast qpos
  have hqp : (q:ℚ)≤p := by exact_mod_cast order
  unfold terminalFactor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxRecDepth 16000 in
theorem five_odd_four_15991_support_data {a e missing : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) :
    (∀ p∈P, oddFour15991SupportGate missing p=true) ∧ 103≤a ∧
    (∀ p∈P, 11677∣p+1 → 934159≤p) ∧ (∀ p∈P, 15991∣p+1 → 31981≤p) ∧
    (∀ s∈oddFourMissing9739Slots, s.2∈P) := by
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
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
  obtain ⟨close,_,unique,blocked,_,square,_,_⟩ := facts prime (hK5 e) balance
  obtain ⟨v,hv,dv,lv⟩ := source127
  have floor11677 (p : ℕ) (hp : p∈P) (d : 11677∣p+1) : 934159≤p := by
    rwa [unique 11677 (prime _ p11677).1 (by decide) (by decide) p hp u hu d du]
  have firstGate (p : ℕ) (hp : p∈P) : oddFour5839SupportGate missing p=true := by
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
  have required := five_odd_four_5839_required_primes prime balance odd no2mod3
    minimum emin four core no313 p997 p5839 ⟨v,hv,dv,lv⟩ supplier997
  have occupied := five_odd_four_5839_occupied_shifts prime balance odd no2mod3
    minimum emin four core no313 p997 p5839 ⟨v,hv,dv,lv⟩ supplier997
  have aMin := five_odd_four_5839_binary_exponent_at_least_103 prime balance ares no2mod3
    minimum emin four core no313 p997 p5839 ⟨v,hv,dv,lv⟩ supplier997
  obtain ⟨p15991, occupied1999⟩ := five_odd_four_997_supplies_1999_by_15991_after_5839
    prime balance ares no2mod3 minimum emin four core no313 p997 p5839 ⟨v,hv,dv,lv⟩ supplier997
  obtain ⟨w, hw, dw, next⟩ := five_odd_four_15991_supplier_cases prime balance no2mod3 core fourDvd p15991
  have floor15991 (p : ℕ) (hp : p∈P) (d : 15991∣p+1) : 31981≤p := by
    rw [unique 15991 (prime _ p15991).1 (by decide) (by decide) p hp w hw d dw]
    rcases next with eq | lower <;> omega
  have no97 : 97∉P := by
    intro mem
    have same := unique 7 (by decide) (by decide) (by decide) 97 mem 13
      (core (by decide)) (by decide) (by decide)
    omega
  have no151 : 151∉P := by
    intro mem
    have same := unique 19 (by decide) (by decide) (by decide) 151 mem 37
      (core (by decide)) (by decide) (by decide)
    omega
  have no163 : 163∉P := fun mem =>
    no2mod3 41 (close 41 (by decide) (by decide) (by decide) 163 mem (by decide)) (by decide)
  have no193 : 193∉P := fun mem =>
    no97 (close 97 (by decide) (by decide) (by decide) 193 mem (by decide))
  have no241 : 241∉P := fun mem =>
    no2mod3 11 (close 11 (by decide) (by decide) (by decide) 241 mem (by decide)) (by decide)
  have baseData : ∀ d∈oddFourMissing1249BaseFactors,
      d.Prime ∧ d≠2 ∧ d∉({5}:Finset ℕ) ∧
      (d%3=2 ∨ (d≤85 ∧ d∉oddFourCore)) := by decide +kernel
  have extraData : ∀ d∈oddFourMissing1249ExtraFactors,
      d.Prime ∧ d≠2 ∧ d∉({5}:Finset ℕ) := by decide +kernel
  have excluded (d : ℕ) (hd : d∈oddFourMissing1249Factors) :
      d.Prime ∧ d≠2 ∧ d∉({5}:Finset ℕ) ∧ d∉P := by
    rcases List.mem_append.mp hd with base|extra
    · obtain ⟨dp,d2,d5,rules⟩ := baseData d base
      refine ⟨dp,d2,d5,?_⟩
      intro mem
      rcases rules with bad|⟨small,disj⟩
      · exact no2mod3 d mem bad
      · exact disj ((five_odd_core_small_primes balance core d small).mp mem)
    · obtain ⟨dp,d2,d5⟩ := extraData d extra
      refine ⟨dp,d2,d5,?_⟩
      simp only [oddFourMissing1249ExtraFactors,List.mem_cons,List.mem_nil_iff,or_false] at extra
      rcases extra with rfl|rfl|rfl|rfl|rfl
      · exact no97
      · exact no151
      · exact no163
      · exact no193
      · exact no241
  have squareData : ∀ d∈oddFourMissing1249SquarePrimes,
      d.Prime ∧ d≠2 ∧ d∉({5}:Finset ℕ) := by decide +kernel
  have gate (p : ℕ) (hp : p∈P) : oddFour15991SupportGate missing p=true := by
    simp only [oddFour15991SupportGate,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨firstGate p hp,?_⟩,?_⟩,?_⟩,?_⟩
    · obtain ⟨s1,s2,s3,s4⟩ := occupied p hp
      exact ⟨s1,s2,s3,s4,occupied1999 p hp,floor15991 p hp⟩
    · simpa using (fun h => (excluded p h).2.2.2 hp : p∉oddFourMissing1249Factors)
    · apply List.all_eq_true.mpr
      intro d hd
      obtain ⟨dp,d2,d5,out⟩ := excluded d hd
      exact decide_eq_true (fun div => out (close d dp d2 d5 p hp div))
    · apply List.all_eq_true.mpr
      intro d hd
      obtain ⟨dp,d2,d5⟩ := squareData d hd
      exact decide_eq_true (square d dp d2 d5 p hp)
  have slotData : ∀ s∈oddFourMissing9739Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ (s.2∈oddFourCore ∨ s.2=997 ∨ s.2=397 ∨ s.2=487 ∨ s.2=823 ∨
        s.2=5839 ∨ s.2=11677 ∨ s.2=24979 ∨ s.2=15991 ∨
        s.2∈({1999,2539,2557,4999,5077,5113,5119,8191}:Finset ℕ)) := by
    decide +kernel
  refine ⟨gate,aMin,floor11677,floor15991,?_⟩
  intro s hs
  obtain ⟨_,_,_,_,sm⟩ := slotData s hs
  rcases sm with h|h|h|h|h|h|h|h|h|h
  · exact core h
  · exact h.symm ▸ p997
  · exact h.symm ▸ p397
  · exact h.symm ▸ p487
  · exact h.symm ▸ p823
  · exact h.symm ▸ p5839
  · exact h.symm ▸ p11677
  · exact h.symm ▸ p24979
  · exact h.symm ▸ p15991
  · exact required h

set_option maxRecDepth 16000 in
theorem five_odd_four_missing9739_excludes {a e : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourMissing9739Special oddFourMissing9739Edge rows = true)
    (slotCap : ∀ s∈oddFourMissing9739Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap11677 : (934160/934158:ℚ)≤profileWeight rows 11677)
    (cap15991 : (31982/31980:ℚ)≤profileWeight rows 15991)
    (gap : (1+1/(2:ℚ)^103)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt 1200000 oddFourMissing9739Keep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (absent : 9739∉P) : False := by
  obtain ⟨gate,aMin,floor11677,floor15991,slotMem⟩ := five_odd_four_15991_support_data
    prime balance ares no2mod3 minimum emin four core no313 p997 p5839 source127 source997
    (by norm_num) (by decide) (by decide) absent
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have keep (p : ℕ) (hp : p∈P) : oddFourMissing9739Keep p=true := by
    unfold oddFourMissing9739Keep
    split
    · exact gate p hp
    · rfl
  have permit (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (_ : r∣1+p)
      (min : ∀ d : ℕ, d.Prime → d≠2 → d≠5 → d∣1+p → r≤d) : oddFourMissing9739Edge r p=true := by
    simp only [oddFourMissing9739Edge,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨gate p hp,(prime p hp).1⟩,?_⟩
    intro d hd dp d2 d5 dd
    exact (not_le_of_gt (Finset.mem_range.mp hd)) (min d dp d2 d5 (by simpa only [Nat.add_comm 1 p] using dd))
  have range := directed_profile_ranges checked
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourMissing9739Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 := by decide +kernel
  have specialData : ∀ r∈oddFourMissing9739Special, r=3 ∨ r=313 ∨ r=11677 ∨ r=15991 ∨
      ∃ s∈oddFourMissing9739Slots, s.1=r := by decide +kernel
  have charge (p : ℕ) (hp : 2<p) : abundance p*profileWeight rows p≤terminalFactor p := by
    rw [←charge_eq hp]
    exact mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFourMissing9739Special)
      (div : r∣1+p) : abundance p*profileWeight rows p≤profileWeight rows r := by
    have dp : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dp).elim
    · exact (no313 p hp dp).elim
    · have hi := floor11677 p hp dp
      exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) hi).trans
        ((show terminalFactor 934159≤934160/934158 by norm_num [terminalFactor]).trans cap11677))
    · have hi := floor15991 p hp dp
      exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) hi).trans
        ((show terminalFactor 31981≤31982/31980 by norm_num [terminalFactor]).trans cap15991))
    · obtain ⟨sp,s2,s5,sd⟩ := slotData s hs
      have same := unique s.1 sp s2 s5 p hp s.2 (slotMem s hs) (eq.symm ▸ dp) sd
      rw [same,←eq]
      exact slotCap s hs
  exact five_directed_balance_excludes_at (by decide) checked gap prime balance aMin emin keep permit special

end Erdos1052.ForcedCore
