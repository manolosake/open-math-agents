import research.erdos1052.FiveOddFourMissing1249Certificate
import research.erdos1052.FiveOddFour1249Next
import research.erdos1052.FiveDirectedBalanceBound

/-! Weighted profiles when 1459 supplies 73 and its own simple supplier is large. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHigh1459Slots : List (ℕ × ℕ) := oddFourMissing1249Slots ++ [(73,1459)]

def oddFourHigh1459Special : Finset ℕ := insert 73 (insert 1249 (insert 1459 oddFourMissing1249Special))

def oddFourHigh1459Gate (missing p : ℕ) : Bool :=
  oddFour997Gate missing p &&
  decide ((61∣p+1 → p=487) ∧ (73∣p+1 → p=1459) ∧ (103∣p+1 → p=823) ∧
    (127∣p+1 → 2539≤p) ∧ (199∣p+1 → p=397) ∧ (997∣p+1 → p=199399 ∨ 510463≤p) ∧
    (1249∣p+1 → 24979≤p) ∧ (1459∣p+1 → 29179≤p)) &&
  (!oddFourMissing1249Factors.contains p) &&
  oddFourMissing1249Factors.all (fun d => decide (¬d∣p+1)) &&
  oddFourMissing1249SquarePrimes.all (fun d => decide (¬d*d∣p+1))

def oddFourHigh1459Edge (missing r p : ℕ) : Bool :=
  oddFourHigh1459Gate missing p && decide p.Prime &&
  decide (∀ d∈Finset.range r, d.Prime → d≠2 → d≠5 → ¬d∣p+1)

def oddFourHigh1459KeepAt (missing cut p : ℕ) : Bool :=
  if p≤cut then oddFourHigh1459Gate missing p else true

def oddFourHigh1459Keep (missing : ℕ) : ℕ → Bool := oddFourHigh1459KeepAt missing 1200000

theorem high1459_edge_of_gate_false {missing r p : ℕ} (h : oddFourHigh1459Gate missing p=false) :
    oddFourHigh1459Edge missing r p=false := by
  simp [oddFourHigh1459Edge,h]

theorem high1459_edge_of_composite {missing r p d : ℕ} (lo : 1<d) (hi : d<p) (div : d∣p) :
    oddFourHigh1459Edge missing r p=false := by
  have h : ¬p.Prime := by
    intro pr
    rcases (Nat.dvd_prime pr).mp div with one|all
    · exact Nat.lt_irrefl 1 (one ▸ lo)
    · exact Nat.lt_irrefl p (all ▸ hi)
  simp [oddFourHigh1459Edge,h]

theorem high1459_edge_of_smaller {missing r p d : ℕ}
    (lo : d<r) (prime : d.Prime) (d2 : d≠2) (d5 : d≠5) (div : d∣p+1) :
    oddFourHigh1459Edge missing r p=false := by
  have h : ¬(∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1) :=
    fun claim => claim d (Finset.mem_range.mpr lo) prime d2 d5 div
  have reject : decide (∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1)=false :=
    decide_eq_false h
  simp only [oddFourHigh1459Edge,reject,Bool.and_false]

private theorem terminal_le_of_le {q p : ℕ} (qpos : 1<q) (order : q≤p) :
    terminalFactor p ≤ terminalFactor q := by
  have hp : (1:ℚ)<p := by exact_mod_cast (qpos.trans_le order)
  have hq : (1:ℚ)<q := by exact_mod_cast qpos
  have hqp : (q:ℚ)≤p := by exact_mod_cast order
  unfold terminalFactor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem directed_profile_charge_at {q p r : ℕ} {special : Finset ℕ} {edge : ℕ → ℕ → Bool}
    {rows : List ParentWeight} (checked : directedProfileOK special edge rows = true)
    (qmin : 2<q) (lo : q≤p) (cap : terminalFactor q≤profileWeight rows r) :
    abundance p*profileWeight rows p≤profileWeight rows r := by
  have range := directed_profile_ranges checked
  calc
    _ ≤ abundance p*potential p :=
      mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
    _ = terminalFactor p := charge_eq (qmin.trans_le lo)
    _ ≤ terminalFactor q := terminal_le_of_le (by omega) lo
    _ ≤ _ := cap

/-- A checked upper bound for any filter retaining the support primes that pass the base gate. -/
def OddFourHigh1459RootBound (P : Finset ℕ) (rows : List ParentWeight)
    (missing cut iMax jCount minA : ℕ) (tail : ℚ) : Prop :=
  ∃ keep : ℕ → Bool,
    (∀ p∈P, oddFourHigh1459KeepAt missing cut p=true → keep p=true) ∧
    (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut keep rows*tail) < 2

set_option maxRecDepth 16000 in
theorem five_odd_four_high1459_excludes_with_root_bound_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (rootBound : OddFourHigh1459RootBound P rows missing cut iMax jCount minA tail)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p → abundance p*profileWeight rows p≤profileWeight rows 1459)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourHigh1459Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  obtain ⟨r,hr,k,shift,mod6,lo⟩ := source997
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := ⟨r,hr,⟨k,shift⟩,lo⟩
  have first := five_odd_four_997_gate prime balance odd no2mod3 core absent mp m2 m5
    no313 p997 source997'
  have source73 : ∃ p∈P,73∣p+1 ∧ 1459≤p := ⟨1459,p1459,by decide,le_rfl⟩
  have supplier997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p := ⟨r,hr,k,shift,mod6,lo⟩
  have p1249 := five_odd_four_997_forces_1249 prime balance odd no2mod3 minimum emin
    four core no313 p997 source73 source127 supplier997
  obtain ⟨t,ht,dt,lt⟩ := five_odd_four_1249_needs_supplier prime balance odd no2mod3 four core p1249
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
  obtain ⟨w,hw,dw,lw⟩ := source1459
  have floor1249 (p : ℕ) (hp : p∈P) (d : 1249∣p+1) : 24979≤p := by
    rwa [unique 1249 (prime _ p1249).1 (by decide) (by decide) p hp t ht d dt]
  have floor1459 (p : ℕ) (hp : p∈P) (d : 1459∣p+1) : 29179≤p := by
    rwa [unique 1459 (prime _ p1459).1 (by decide) (by decide) p hp w hw d dw]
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
  have gate (p : ℕ) (hp : p∈P) : oddFourHigh1459Gate missing p=true := by
    simp only [oddFourHigh1459Gate,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨⟨⟨first p hp,?_,?_,?_,?_,?_,?_,floor1249 p hp,floor1459 p hp⟩,?_⟩,?_⟩,?_⟩
    · exact fun d => unique 61 (by decide) (by decide) (by decide) p hp 487 p487 d (by decide)
    · exact fun d => unique 73 (by decide) (by decide) (by decide) p hp 1459 p1459 d (by decide)
    · exact fun d => unique 103 (by decide) (by decide) (by decide) p hp 823 p823 d (by decide)
    · intro d
      rwa [unique 127 (by decide) (by decide) (by decide) p hp v hv d dv]
    · exact fun d => unique 199 (by decide) (by decide) (by decide) p hp 397 p397 d (by decide)
    · intro d
      rwa [unique 997 (by decide +kernel) (by decide) (by decide) p hp r hr d ⟨k,shift⟩]
    · simpa using (fun h => (excluded p h).2.2.2 hp : p∉oddFourMissing1249Factors)
    · apply List.all_eq_true.mpr
      intro d hd
      obtain ⟨dp,d2,d5,out⟩ := excluded d hd
      exact decide_eq_true (fun div => out (close d dp d2 d5 p hp div))
    · apply List.all_eq_true.mpr
      intro d hd
      obtain ⟨dp,d2,d5⟩ := squareData d hd
      exact decide_eq_true (square d dp d2 d5 p hp)
  have keep (p : ℕ) (hp : p∈P) : oddFourHigh1459KeepAt missing cut p=true := by
    unfold oddFourHigh1459KeepAt
    split
    · exact gate p hp
    · rfl
  have permit (p : ℕ) (hp : p∈P) (q : ℕ) (_ : q∈P) (_ : q∣1+p)
      (min : ∀ d : ℕ, d.Prime → d≠2 → d≠5 → d∣1+p → q≤d) : oddFourHigh1459Edge missing q p=true := by
    simp only [oddFourHigh1459Edge,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨gate p hp,(prime p hp).1⟩,?_⟩
    intro d hd dp d2 d5 dd
    exact (not_le_of_gt (Finset.mem_range.mp hd)) (min d dp d2 d5 (by simpa only [Nat.add_comm 1 p] using dd))
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourHigh1459Slots, s.1∉({5}:Finset ℕ) ∧ s.1∣s.2+1 ∧
      (s.2∈oddFourCore ∨ s.2=997 ∨ s.2=397 ∨ s.2=487 ∨ s.2=823 ∨ s.2=1459) := by decide +kernel
  have specialData : ∀ q∈oddFourHigh1459Special, q=3 ∨ q=313 ∨ q=1249 ∨ q=1459 ∨
      ∃ s∈oddFourHigh1459Slots, s.1=q := by decide +kernel
  have chargeSpecial (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) (sq : q∈special)
      (div : q∣1+p) : abundance p*profileWeight rows p≤profileWeight rows q := by
    have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases base : q∈oddFourHigh1459Special
    swap
    · exact chargeExtra p hp q hq sq base div
    rcases specialData q base with rfl|rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dp).elim
    · exact (no313 p hp dp).elim
    · exact charge1249 p hp dp (floor1249 p hp dp)
    · exact charge1459 p hp dp (floor1459 p hp dp)
    · obtain ⟨s5,sd,sm⟩ := slotData s hs
      have mem : s.2∈P := by
        rcases sm with h|h|h|h|h|h
        · exact core h
        · exact h.symm ▸ p997
        · exact h.symm ▸ p397
        · exact h.symm ▸ p487
        · exact h.symm ▸ p823
        · exact h.symm ▸ p1459
      have same := unique q (prime _ hq).1 (prime _ hq).2 (eq ▸ s5) p hp s.2 mem dp (eq ▸ sd)
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨keepRoots,retain,gap⟩ := rootBound
  exact five_directed_balance_excludes_sized_at (keep:=keepRoots) iMin jMin tailBound cutMin checked gap
    prime balance aLower emin (fun p hp => retain p hp (keep p hp)) permit chargeSpecial

set_option maxRecDepth 16000 in
theorem five_odd_four_high1459_excludes_with_charges_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p → abundance p*profileWeight rows p≤profileWeight rows 1459)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourHigh1459Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_high1459_excludes_with_root_bound_sized
    cutMin checked slotCap iMin jMin tailBound aLower ⟨oddFourHigh1459KeepAt missing cut,fun _ _ h =>
    h,gap⟩ prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 mp m2 m5 absent charge1249 charge1459 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_high1459_excludes_with_charges {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt missing cut) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p → abundance p*profileWeight rows p≤profileWeight rows 1459)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourHigh1459Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_high1459_excludes_with_charges_sized
    (iMax:=20) (jCount:=9) (tail:=1/(1-directedRootTailLoss))
    cutMin checked slotCap (by decide) (by decide) directedRootTailFactor_legacy_le minimum ?_ prime balance
    odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 mp m2 m5 absent
    charge1249 charge1459 chargeExtra
  simpa only [directedRootRectangleAt,div_eq_mul_inv,one_div,one_mul] using gap

set_option maxRecDepth 16000 in
theorem five_odd_four_high1459_excludes_with {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (24980/24978:ℚ)≤profileWeight rows 1249)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt missing cut) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p → abundance p*profileWeight rows p≤profileWeight rows 1459)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourHigh1459Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  apply five_odd_four_high1459_excludes_with_charges cutMin checked slotCap gap prime balance odd
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 mp m2 m5 absent
  · intro p _ _ lo
    exact directed_profile_charge_at checked (by decide) lo
      ((show terminalFactor 24979≤24980/24978 by norm_num [terminalFactor]).trans cap1249)
  · exact charge1459
  · exact chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_high1459_excludes {a e missing : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourHigh1459Special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (24980/24978:ℚ)≤profileWeight rows 1249)
    (cap1459 : (29180/29178:ℚ)≤profileWeight rows 1459)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt 1200000 (oddFourHigh1459Keep missing) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  apply five_odd_four_high1459_excludes_with (by decide : 2≤1200000) checked slotCap cap1249
    gap prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 mp m2 m5 absent
  · intro p _ _ lo
    exact directed_profile_charge_at checked (by decide) lo
      ((show terminalFactor 29179≤29180/29178 by norm_num [terminalFactor]).trans cap1459)
  · intro _ _ _ _ yes no _
    exact (no yes).elim

end Erdos1052.ForcedCore
