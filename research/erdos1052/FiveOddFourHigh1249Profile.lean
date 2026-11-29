import research.erdos1052.FiveOddFourMissing1249Profile
import research.erdos1052.FiveOddFour1249SupplierCases

/-! The profile when the 5839 branch uses a large supplier of 1249. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHigh1249Slots : List (ℕ × ℕ) :=
  oddFourMissing1249Slots ++ [(73,5839),(5839,11677)]

def oddFourHigh1249Special : Finset ℕ :=
  {3,7,13,19,31,37,61,73,79,103,157,199,313,499,1249,5839,11677,159871}

def oddFourHigh1249Gate (p : ℕ) : Bool :=
  oddFour997Gate 11 p &&
  decide ((61∣p+1 → p=487) ∧ (103∣p+1 → p=823) ∧ (199∣p+1 → p=397) ∧
    (73∣p+1 → p=5839) ∧ (127∣p+1 → 2539≤p) ∧ (997∣p+1 → p=199399 ∨ 510463≤p) ∧
    (1249∣p+1 → 159871≤p) ∧ (5839∣p+1 → p=11677) ∧ (11677∣p+1 → 934159≤p)) &&
  (!oddFourMissing1249Factors.contains p) &&
  oddFourMissing1249Factors.all (fun d => decide (¬d∣p+1)) &&
  oddFourMissing1249SquarePrimes.all (fun d => decide (¬d*d∣p+1))

def oddFourHigh1249Edge (r p : ℕ) : Bool :=
  oddFourHigh1249Gate p && decide p.Prime &&
  decide (∀ d∈Finset.range r, d.Prime → d≠2 → d≠5 → ¬d∣p+1)

def oddFourHigh1249Keep (p : ℕ) : Bool :=
  if p≤3600000 then oddFourHigh1249Gate p else true

theorem high1249_edge_of_gate_false {r p : ℕ} (h : oddFourHigh1249Gate p=false) :
    oddFourHigh1249Edge r p=false := by
  simp [oddFourHigh1249Edge,h]

theorem high1249_edge_of_composite {r p d : ℕ} (lo : 1<d) (hi : d<p) (div : d∣p) :
    oddFourHigh1249Edge r p=false := by
  have h : ¬p.Prime := by
    intro pr
    rcases (Nat.dvd_prime pr).mp div with one|all
    · exact Nat.lt_irrefl 1 (one ▸ lo)
    · exact Nat.lt_irrefl p (all ▸ hi)
  simp [oddFourHigh1249Edge,h]

theorem high1249_edge_of_smaller {r p d : ℕ}
    (lo : d<r) (prime : d.Prime) (d2 : d≠2) (d5 : d≠5) (div : d∣p+1) :
    oddFourHigh1249Edge r p=false := by
  have h : ¬(∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1) :=
    fun claim => claim d (Finset.mem_range.mpr lo) prime d2 d5 div
  have reject : decide (∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1)=false :=
    decide_eq_false h
  simp only [oddFourHigh1249Edge,reject,Bool.and_false]

private theorem terminal_le_of_le {q p : ℕ} (qpos : 1<q) (order : q≤p) :
    terminalFactor p ≤ terminalFactor q := by
  have hp : (1:ℚ)<p := by exact_mod_cast (qpos.trans_le order)
  have hq : (1:ℚ)<q := by exact_mod_cast qpos
  have hqp : (q:ℚ)≤p := by exact_mod_cast order
  unfold terminalFactor
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

set_option maxRecDepth 16000 in
private theorem high1249Gate {a e r k t : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (no313 : ∀ p∈P,¬313∣p+1)
    (p397 : 397∈P) (p487 : 487∈P) (p823 : 823∈P) (p997 : 997∈P)
    (p5839 : 5839∈P) (p11677 : 11677∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source11677 : ∃ p∈P,11677∣p+1 ∧ 934159≤p)
    (hr : r∈P) (shift : r+1=997*k) (lo : 121633≤r) (cases : r=199399 ∨ 510463≤r)
    (ht : t∈P) (dt : 1249∣t+1) (floor : 159871≤t) :
    ∀ p∈P, oddFourHigh1249Gate p=true := by
  have absent : 11∉P := fun h => no2mod3 11 h (by decide)
  have first := five_odd_four_997_gate prime balance odd no2mod3 core absent
    (by decide) (by decide) (by decide) no313 p997 ⟨r,hr,⟨k,shift⟩,lo⟩
  obtain ⟨close,_,unique,_,_,square,_,_⟩ := facts prime (hK5 e) balance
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
  have missing (d : ℕ) (hd : d∈oddFourMissing1249Factors) :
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
  obtain ⟨v,hv,dv,lv⟩ := source127
  obtain ⟨u,hu,du,lu⟩ := source11677
  intro p hp
  simp only [oddFourHigh1249Gate,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨first p hp,?_⟩,?_⟩,?_⟩,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun d => unique 61 (by decide) (by decide) (by decide) p hp 487 p487 d (by decide)
    · exact fun d => unique 103 (by decide) (by decide) (by decide) p hp 823 p823 d (by decide)
    · exact fun d => unique 199 (by decide) (by decide) (by decide) p hp 397 p397 d (by decide)
    · exact fun d => unique 73 (by decide) (by decide) (by decide) p hp 5839 p5839 d (by decide)
    · intro d
      rwa [unique 127 (by decide) (by decide) (by decide) p hp v hv d dv]
    · intro d
      rwa [unique 997 (by decide +kernel) (by decide) (by decide) p hp r hr d ⟨k,shift⟩]
    · intro d
      rwa [unique 1249 (by norm_num) (by decide) (by decide) p hp t ht d dt]
    · exact fun d => unique 5839 (prime _ p5839).1 (by decide) (by decide) p hp 11677 p11677 d (by decide)
    · intro d
      rwa [unique 11677 (prime _ p11677).1 (by decide) (by decide) p hp u hu d du]
  · simpa using (fun h => (missing p h).2.2.2 hp : p∉oddFourMissing1249Factors)
  · apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨dp,d2,d5,out⟩ := missing d hd
    exact decide_eq_true (fun div => out (close d dp d2 d5 p hp div))
  · apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨dp,d2,d5⟩ := squareData d hd
    exact decide_eq_true (square d dp d2 d5 p hp)

set_option maxRecDepth 16000 in
theorem five_odd_four_high1249_excludes {a e t : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourHigh1249Special oddFourHigh1249Edge rows = true)
    (slotCap : ∀ s∈oddFourHigh1249Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (257294/257292:ℚ)≤profileWeight rows 1249)
    (cap11677 : (934160/934158:ℚ)≤profileWeight rows 11677)
    (cap159871 : (3197420/3197418:ℚ)≤profileWeight rows 159871)
    (link159871 : abundance 159871*profileWeight rows 159871≤profileWeight rows 1249)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt 3600000 oddFourHigh1249Keep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P) (p11677 : 11677∈P)
    (source127 : ∃ p∈P, 127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P, ∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source11677 : ∃ p∈P, 11677∣p+1 ∧ 934159≤p)
    (ht : t∈P) (dt : 1249∣t+1) (lo1249 : 159871≤t) : False := by
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨r,hr,k,shift,mod6,lo⟩ := source997
  have floor := five_odd_four_997_floor133597 prime balance odd no2mod3 minimum emin
    core no313 p997 hr shift mod6 lo
  have cases := five_odd_four_997_supplier_cases prime balance no2mod3 core hr floor shift mod6
  have forced := five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin four
    core no313 p997 ⟨r,hr,⟨k,shift⟩,lo⟩
  have p397 := (forced 397 (by decide)).1
  have p487 := (forced 487 (by decide)).1
  have p823 := (forced 823 (by decide)).1
  have gate := high1249Gate prime balance odd no2mod3 core no313 p397 p487 p823 p997
    p5839 p11677 source127 source11677 hr shift lo cases ht dt lo1249
  have range := directed_profile_ranges checked
  have permitted (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (_ : r∣1+p)
      (min : ∀ d : ℕ, d.Prime → d≠2 → d≠5 → d∣1+p → r≤d) :
      oddFourHigh1249Edge r p=true := by
    simp only [oddFourHigh1249Edge,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨gate p hp,(prime p hp).1⟩,?_⟩
    intro d hd dp d2 d5 div
    exact (not_le_of_gt (Finset.mem_range.mp hd)) (min d dp d2 d5 (by simpa [Nat.add_comm 1 p] using div))
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourHigh1249Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧
      (s.2∈oddFourCore ∨ s.2=997 ∨ s.2=397 ∨ s.2=487 ∨ s.2=823 ∨ s.2=5839 ∨ s.2=11677) := by
    decide +kernel
  have specialData : ∀ r∈oddFourHigh1249Special, r=3 ∨ r=313 ∨ r=1249 ∨ r=11677 ∨ r=159871 ∨
      ∃ s∈oddFourHigh1249Slots, s.1=r := by decide +kernel
  have charge (p : ℕ) (hp : 2<p) : abundance p*profileWeight rows p≤terminalFactor p := by
    rw [←charge_eq hp]
    exact mul_le_mul_of_nonneg_left (seededProfile_bounds range p).2 (by unfold abundance; positivity)
  obtain ⟨u,hu,du,lu⟩ := source11677
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (hr : r∈P) (sr : r∈oddFourHigh1249Special)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · have same := unique 1249 (by norm_num) (by decide) (by decide) p hp t ht dr dt
      have large : 159871≤p := same.symm ▸ lo1249
      rcases five_odd_four_1249_supplier_cases prime balance no2mod3 core p487 p5839 hp dr (by omega)
        with no|rfl|hi
      · omega
      · exact link159871
      · exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) hi).trans
          ((show terminalFactor 257293≤257294/257292 by norm_num [terminalFactor]).trans cap1249))
    · have same := unique 11677 (prime _ hr).1 (by decide) (by decide) p hp u hu dr du
      have hi : 934159≤p := same.symm ▸ lu
      exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) hi).trans
        ((show terminalFactor 934159≤934160/934158 by norm_num [terminalFactor]).trans cap11677))
    · obtain ⟨v,hv,dv,lv⟩ := five_odd_four_159871_needs_supplier prime balance no2mod3 core fourDvd hr
      have same := unique 159871 (prime _ hr).1 (by decide) (by decide) p hp v hv dr dv
      have hi : 3197419≤p := same.symm ▸ lv
      exact (charge p (by omega)).trans ((terminal_le_of_le (by decide) hi).trans
        ((show terminalFactor 3197419≤3197420/3197418 by norm_num [terminalFactor]).trans cap159871))
    · obtain ⟨sp,s2,s5,sd,sm⟩ := slotData s hs
      have mem : s.2∈P := by
        rcases sm with h|h|h|h|h|h|h
        · exact core h
        · exact h.symm ▸ p997
        · exact h.symm ▸ p397
        · exact h.symm ▸ p487
        · exact h.symm ▸ p823
        · exact h.symm ▸ p5839
        · exact h.symm ▸ p11677
      have same := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance permitted special
  have keep (p : ℕ) (hp : p∈L) : oddFourHigh1249Keep p=true := by
    unfold oddFourHigh1249Keep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound_at (keep := oddFourHigh1249Keep) 3600000 (by decide) range L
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
