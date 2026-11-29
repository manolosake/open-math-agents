import research.erdos1052.FiveOddFour997Next

/-! A wider root profile under absence of 1249 in the large-997 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourMissing1249Slots : List (ℕ × ℕ) := oddFour997Slots ++ [(61,487),(103,823),(199,397)]

def oddFourMissing1249Special : Finset ℕ := {3,7,13,19,31,37,61,79,103,157,199,313,499}

def oddFourMissing1249BaseFactors : List ℕ :=
  [11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197]

def oddFourMissing1249ExtraFactors : List ℕ := [97,151,163,193,241]

def oddFourMissing1249Factors : List ℕ :=
  oddFourMissing1249BaseFactors ++ oddFourMissing1249ExtraFactors

def oddFourMissing1249SquarePrimes : List ℕ :=
  (oddFourTrialDivisors ++ oddFourHighTrialDivisors).filter (fun p => p != 2 && p != 5)

def oddFourMissing1249Gate (p : ℕ) : Bool :=
  oddFour997Gate 1249 p &&
  decide ((61∣p+1 → p=487) ∧ (103∣p+1 → p=823) ∧ (199∣p+1 → p=397) ∧
    (73∣p+1 → 1459≤p) ∧ (127∣p+1 → 2539≤p) ∧
    (997∣p+1 → p=199399 ∨ 510463≤p)) &&
  (!oddFourMissing1249Factors.contains p) &&
  oddFourMissing1249Factors.all (fun d => decide (¬d∣p+1)) &&
  oddFourMissing1249SquarePrimes.all (fun d => decide (¬d*d∣p+1))

def oddFourMissing1249Keep (p : ℕ) : Bool :=
  if p≤2400000 then oddFourMissing1249Gate p else true

set_option maxRecDepth 16000 in
private theorem missing1249Gate {a e r k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (absent : 1249∉P) (p397 : 397∈P) (p487 : 487∈P) (p823 : 823∈P) (p997 : 997∈P)
    (source73 : ∃ p∈P,73∣p+1 ∧ 1459≤p) (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (hr : r∈P) (shift : r+1=997*k) (lo : 121633≤r) (cases : r=199399 ∨ 510463≤r) :
    ∀ p∈P, oddFourMissing1249Gate p=true := by
  have first := five_odd_four_997_gate prime balance odd no2mod3 core absent
    (by norm_num) (by decide) (by decide) no313 p997 ⟨r,hr,⟨k,shift⟩,lo⟩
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
  obtain ⟨s,hs,ds,ls⟩ := source73
  obtain ⟨t,ht,dt,lt⟩ := source127
  intro p hp
  simp only [oddFourMissing1249Gate,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨first p hp,?_⟩,?_⟩,?_⟩,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact fun d => unique 61 (by decide) (by decide) (by decide) p hp 487 p487 d (by decide)
    · exact fun d => unique 103 (by decide) (by decide) (by decide) p hp 823 p823 d (by decide)
    · exact fun d => unique 199 (by decide) (by decide) (by decide) p hp 397 p397 d (by decide)
    · intro d
      rwa [unique 73 (by decide) (by decide) (by decide) p hp s hs d ds]
    · intro d
      rwa [unique 127 (by decide) (by decide) (by decide) p hp t ht d dt]
    · intro d
      rwa [unique 997 (by decide +kernel) (by decide) (by decide) p hp r hr d ⟨k,shift⟩]
  · simpa using (fun h => (missing p h).2.2.2 hp : p∉oddFourMissing1249Factors)
  · apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨dp,d2,d5,out⟩ := missing d hd
    exact decide_eq_true (fun div => out (close d dp d2 d5 p hp div))
  · apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨dp,d2,d5⟩ := squareData d hd
    exact decide_eq_true (square d dp d2 d5 p hp)

set_option maxRecDepth 12000 in
theorem five_odd_four_missing1249_excludes {a e : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourMissing1249Special (fun _ => oddFourMissing1249Gate) rows = true)
    (slotCap : ∀ s∈oddFourMissing1249Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt 2400000 oddFourMissing1249Keep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (source73 : ∃ p∈P, 73∣p+1 ∧ 1459≤p) (source127 : ∃ p∈P, 127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P, ∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p) (absent : 1249∉P) : False := by
  obtain ⟨r,hr,k,shift,mod6,lo⟩ := source997
  have floor := five_odd_four_997_floor133597 prime balance odd no2mod3 minimum emin
    core no313 p997 hr shift mod6 lo
  have cases := five_odd_four_997_supplier_cases prime balance no2mod3 core hr floor shift mod6
  have forced := five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin four
    core no313 p997 ⟨r,hr,⟨k,shift⟩,lo⟩
  have p397 := (forced 397 (by decide)).1
  have p487 := (forced 487 (by decide)).1
  have p823 := (forced 823 (by decide)).1
  have gate := missing1249Gate prime balance odd no2mod3 core no313 absent
    p397 p487 p823 p997 source73 source127 hr shift lo cases
  have range := directed_profile_ranges checked
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourMissing1249Slots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ (s.2∈oddFourCore ∨ s.2=997 ∨ s.2=397 ∨ s.2=487 ∨ s.2=823) := by
    decide +kernel
  have specialData : ∀ r∈oddFourMissing1249Special, r=3 ∨ r=313 ∨
      ∃ s∈oddFourMissing1249Slots, s.1=r := by decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFourMissing1249Special)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · obtain ⟨sp,s2,s5,sd,whereMem⟩ := slotData s hs
      have mem : s.2∈P := by
        rcases whereMem with h|h|h|h|h
        · exact core h
        · exact h.symm ▸ p997
        · exact h.symm ▸ p397
        · exact h.symm ▸ p487
        · exact h.symm ▸ p823
      have same : p=s.2 := unique s.1 sp s2 s5 p hp s.2 mem (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance (fun p hp _ _ _ _ => gate p hp) special
  have keep (p : ℕ) (hp : p∈L) : oddFourMissing1249Keep p=true := by
    unfold oddFourMissing1249Keep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound_at (keep := oddFourMissing1249Keep) 2400000 (by decide) range L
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
