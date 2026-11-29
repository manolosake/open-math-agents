import research.erdos1052.FiveOddFourPrime397
import research.erdos1052.FiveOddFourArithmetic

/-!
# Weight bounds when 997 supplies 499
-/

namespace Erdos1052.OddFourSupport

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourSmallSpecial : Finset ℕ := {3,7,13,19,31,37,79,157,313,499,997,1993}

def oddFourExtraTrialDivisors : List ℕ :=
  [67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,
    167,173,179,181,191,193,197,199]

def oddFourSmallGate (p : ℕ) : Bool :=
  oddFourSlotGate 487 false p &&
  decide ((499∣p+1 → p=997) ∧ (997∣p+1 → p=1993 ∨ 121633≤p) ∧
    (1993∣p+1 → 1642231≤p)) &&
  oddFourExtraTrialDivisors.all (fun d => decide (p≤d ∨ ¬d∣p))

def oddFourSmallKeep (p : ℕ) : Bool :=
  if p≤30000 then oddFourSmallGate p else true

private theorem odd_four_small_gate_true {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2)
    (core : oddFourCore⊆P) (missing : 487∉P) (no313 : ∀ p∈P, ¬313∣p+1)
    (s499 : ∀ p∈P, 499∣p+1 → p=997)
    (s997 : ∀ p∈P, 997∣p+1 → p=1993 ∨ 121633≤p)
    (s1993 : ∀ p∈P, 1993∣p+1 → 1642231≤p) :
    ∀ p∈P, oddFourSmallGate p = true := by
  have base := odd_four_slot_gate_true (large:=false) prime balance odd no2mod3 core missing
    (by norm_num) (by decide) (by decide) no313 (fun p hp h => Or.inl (s499 p hp h))
  have nonunit : ∀ d∈oddFourExtraTrialDivisors, 1<d := by decide +kernel
  intro p hp
  simp only [oddFourSmallGate,Bool.and_eq_true]
  refine ⟨⟨base p hp,decide_eq_true ⟨s499 p hp,s997 p hp,s1993 p hp⟩⟩,List.all_eq_true.mpr ?_⟩
  intro d hd
  apply decide_eq_true
  by_cases h : p≤d
  · exact Or.inl h
  · right
    intro div
    rcases (Nat.dvd_prime (prime p hp).1).mp div with one|eq
    · have lo := nonunit d hd
      omega
    · omega

private theorem charge_of_size {p q : ℕ} {rows : List ParentWeight} (pq : q≤p)
    (qmin : 2<q) (weight : profileWeight rows p≤potential p) :
    abundance p*profileWeight rows p≤terminalFactor q := by
  have hp : 2<p := qmin.trans_le pq
  have qr : (2:ℚ)<q := by exact_mod_cast qmin
  have order : (q:ℚ)≤p := by exact_mod_cast pq
  calc
    _ ≤ abundance p*potential p := mul_le_mul_of_nonneg_left weight (by unfold abundance; positivity)
    _ = terminalFactor p := charge_eq hp
    _ ≤ terminalFactor q := by
      unfold terminalFactor
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith

set_option maxRecDepth 14000 in
theorem five_odd_four_small_excludes {a e : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK oddFourSmallSpecial (fun _ => oddFourSmallGate) rows = true)
    (slotCap : ∀ s∈oddFourSlots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap499 : abundance 997*profileWeight rows 997≤profileWeight rows 499)
    (cap997small : abundance 1993*profileWeight rows 1993≤profileWeight rows 997)
    (cap997large : terminalFactor 121633≤profileWeight rows 997)
    (cap1993 : terminalFactor 1642231≤profileWeight rows 1993)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangle oddFourSmallKeep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2) (a_min : 20≤a) (e_min : 284≤e)
    (core : oddFourCore⊆P) (missing : 487∉P) (no313 : ∀ p∈P, ¬313∣p+1)
    (s499 : ∀ p∈P, 499∣p+1 → p=997)
    (s997 : ∀ p∈P, 997∣p+1 → p=1993 ∨ 121633≤p)
    (s1993 : ∀ p∈P, 1993∣p+1 → 1642231≤p) : False := by
  have gate := odd_four_small_gate_true prime balance odd no2mod3 core missing no313 s499 s997 s1993
  have allowed (p : ℕ) (hp : p∈P) (r : ℕ) (_hr : r∈P) (_div : r∣1+p)
      (_min : ∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c) :
      (fun _ => oddFourSmallGate) r p = true := gate p hp
  have range := directed_profile_ranges checked
  obtain ⟨_,_,unique,blocked,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no3 := blocked 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have slotData : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1∉({5}:Finset ℕ) ∧
      s.1∣s.2+1 ∧ s.2∈oddFourCore := by decide +kernel
  have specialData : ∀ r∈oddFourSmallSpecial, r=3 ∨ r=313 ∨ r=499 ∨ r=997 ∨ r=1993 ∨
      ∃ s∈oddFourSlots, s.1=r := by decide +kernel
  have special (p : ℕ) (hp : p∈P) (r : ℕ) (_ : r∈P) (sr : r∈oddFourSmallSpecial)
      (div : r∣1+p) : abundance p*profileWeight rows p ≤ profileWeight rows r := by
    have dr : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases specialData r sr with rfl|rfl|rfl|rfl|rfl|⟨s,hs,eq⟩
    · exact (no3 p hp dr).elim
    · exact (no313 p hp dr).elim
    · rw [s499 p hp dr]
      exact cap499
    · rcases s997 p hp dr with rfl|big
      · exact cap997small
      · exact (charge_of_size big (by decide) (seededProfile_bounds range p).2).trans cap997large
    · exact (charge_of_size (s1993 p hp dr) (by decide) (seededProfile_bounds range p).2).trans cap1993
    · obtain ⟨sp,s2,s5,sd,mem⟩ := slotData s hs
      have same : p=s.2 := unique s.1 sp s2 s5 p hp s.2 (core mem) (eq.symm ▸ dr) sd
      rw [same,←eq]
      exact slotCap s hs
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance allowed special
  have keep (p : ℕ) (hp : p∈L) : oddFourSmallKeep p = true := by
    unfold oddFourSmallKeep
    split
    · exact gate p (sub hp)
    · rfl
  have upper := five_directed_root_product_bound (keep := oddFourSmallKeep) range L
    (fun p hp => prime p (sub hp)) keep leaves
  have weight_pos : 0 ≤ ∏ q ∈ L, abundance q*profileWeight rows q :=
    Finset.prod_nonneg fun p _ => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds range p).1)
  have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have inequality : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*(∏ q ∈ L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) a_min)
        (coeff 5 (by norm_num) e_min) (by positivity) (by positivity)) weight_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ inequality



def oddFourSmallRows : List ParentWeight := [
  ⟨3, 0, 1/1⟩,
  ⟨7, 0, 35840/32919⟩,
  ⟨13, 0, 33280/32919⟩,
  ⟨19, 0, 48640/46671⟩,
  ⟨31, 0, 158720/156069⟩,
  ⟨37, 0, 47360/46671⟩,
  ⟨61, 28, 156160/156069⟩,
  ⟨73, 13, 46720/46671⟩,
  ⟨79, 0, 316/313⟩,
  ⟨103, 7, 32960/32919⟩,
  ⟨127, 13, 31750/31731⟩,
  ⟨157, 0, 314/313⟩,
  ⟨199, 1, 127360/127029⟩,
  ⟨313, 0, 1/1⟩,
  ⟨397, 29, 127040/127029⟩,
  ⟨499, 0, 822352/821115⟩,
  ⟨823, 39, 32920/32919⟩,
  ⟨997, 0, 821528/821115⟩,
  ⟨1249, 12, 199840/199827⟩,
  ⟨1279, 1, 163712/163611⟩,
  ⟨1459, 1, 46688/46671⟩,
  ⟨1951, 7, 156080/156069⟩,
  ⟨1993, 0, 821116/821115⟩,
  ⟨1999, 4, 127936/127923⟩,
  ⟨2539, 1, 63475/63462⟩,
  ⟨2557, 1, 163648/163611⟩,
  ⟨2683, 33, 91222/91221⟩,
  ⟨2917, 15, 46672/46671⟩,
  ⟨3049, 3, 12196/12195⟩,
  ⟨4999, 15, 79984/79983⟩,
  ⟨5077, 24, 126925/126924⟩,
  ⟨5113, 6, 163616/163611⟩,
  ⟨5119, 24, 127975/127974⟩,
  ⟨8191, 1, 163820/163809⟩,
  ⟨12703, 9, 127030/127029⟩,
  ⟨12799, 9, 127990/127989⟩,
  ⟨15607, 9, 156070/156069⟩,
  ⟨15991, 1, 127928/127923⟩,
  ⟨16381, 9, 163810/163809⟩,
  ⟨17467, 9, 174670/174669⟩,
  ⟨20479, 6, 143353/143352⟩,
  ⟨24979, 1, 199832/199827⟩,
  ⟨31981, 3, 127924/127923⟩,
  ⟨40903, 3, 163612/163611⟩,
  ⟨41149, 3, 164596/164595⟩,
  ⟨49957, 3, 199828/199827⟩,
  ⟨58339, 3, 233356/233355⟩,
  ⟨118051, 3, 472204/472203⟩
]

def oddFourSmallRootCaps : List ℚ := [390625000/390262131, 8437760000/7664451633, 655360000000000000000/522597046365696582567, 640000000000000000/625597395980689899, 1024000000000/975431093931, 250000000000/249997400001, 1280000000/1269208269, 655360000000000000/654442298445763611, 12800000000000/12798899872011, 2560000000000/2559479936013, 163840000000000000000/163833589350816025599, 29360128000000000/29358370331153919, 26843545600000000000/26838455656873123809, 1073741824000000000/1073714519107624959, 26843545600000000000000/26843477438372106649599, 1073741824000000000000000/1073741550950812266495999, 562949953421312000000000000000/562941019322842226691042495693, 2748779069440000000000000/2748774868156688794255359, 42949672960000/42949508857857, 40960000000/40959999999]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_0 :
    let row : ParentWeight := ⟨3, 0, 1/1⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_1 :
    let row : ParentWeight := ⟨7, 0, 35840/32919⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_2 :
    let row : ParentWeight := ⟨13, 0, 33280/32919⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_3 :
    let row : ParentWeight := ⟨19, 0, 48640/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_4 :
    let row : ParentWeight := ⟨31, 0, 158720/156069⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_5 :
    let row : ParentWeight := ⟨37, 0, 47360/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_6 :
    let row : ParentWeight := ⟨61, 28, 156160/156069⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_7 :
    let row : ParentWeight := ⟨73, 13, 46720/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_8 :
    let row : ParentWeight := ⟨79, 0, 316/313⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_9 :
    let row : ParentWeight := ⟨103, 7, 32960/32919⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_10 :
    let row : ParentWeight := ⟨127, 13, 31750/31731⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_11 :
    let row : ParentWeight := ⟨157, 0, 314/313⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_12 :
    let row : ParentWeight := ⟨199, 1, 127360/127029⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_13 :
    let row : ParentWeight := ⟨313, 0, 1/1⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_14 :
    let row : ParentWeight := ⟨397, 29, 127040/127029⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_15 :
    let row : ParentWeight := ⟨499, 0, 822352/821115⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_16 :
    let row : ParentWeight := ⟨823, 39, 32920/32919⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_17 :
    let row : ParentWeight := ⟨997, 0, 821528/821115⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_18 :
    let row : ParentWeight := ⟨1249, 12, 199840/199827⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_19 :
    let row : ParentWeight := ⟨1279, 1, 163712/163611⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_20 :
    let row : ParentWeight := ⟨1459, 1, 46688/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_21 :
    let row : ParentWeight := ⟨1951, 7, 156080/156069⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_22 :
    let row : ParentWeight := ⟨1993, 0, 821116/821115⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_23 :
    let row : ParentWeight := ⟨1999, 4, 127936/127923⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_24 :
    let row : ParentWeight := ⟨2539, 1, 63475/63462⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_25 :
    let row : ParentWeight := ⟨2557, 1, 163648/163611⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_26 :
    let row : ParentWeight := ⟨2683, 33, 91222/91221⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_27 :
    let row : ParentWeight := ⟨2917, 15, 46672/46671⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_28 :
    let row : ParentWeight := ⟨3049, 3, 12196/12195⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_29 :
    let row : ParentWeight := ⟨4999, 15, 79984/79983⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_30 :
    let row : ParentWeight := ⟨5077, 24, 126925/126924⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_31 :
    let row : ParentWeight := ⟨5113, 6, 163616/163611⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_32 :
    let row : ParentWeight := ⟨5119, 24, 127975/127974⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_33 :
    let row : ParentWeight := ⟨8191, 1, 163820/163809⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_34 :
    let row : ParentWeight := ⟨12703, 9, 127030/127029⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_35 :
    let row : ParentWeight := ⟨12799, 9, 127990/127989⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_36 :
    let row : ParentWeight := ⟨15607, 9, 156070/156069⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_37 :
    let row : ParentWeight := ⟨15991, 1, 127928/127923⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_38 :
    let row : ParentWeight := ⟨16381, 9, 163810/163809⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_39 :
    let row : ParentWeight := ⟨17467, 9, 174670/174669⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_40 :
    let row : ParentWeight := ⟨20479, 6, 143353/143352⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_41 :
    let row : ParentWeight := ⟨24979, 1, 199832/199827⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_42 :
    let row : ParentWeight := ⟨31981, 3, 127924/127923⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_43 :
    let row : ParentWeight := ⟨40903, 3, 163612/163611⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_44 :
    let row : ParentWeight := ⟨41149, 3, 164596/164595⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_45 :
    let row : ParentWeight := ⟨49957, 3, 199828/199827⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_46 :
    let row : ParentWeight := ⟨58339, 3, 233356/233355⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_row_47 :
    let row : ParentWeight := ⟨118051, 3, 472204/472203⟩
    1≤row.cap ∧ row.cap≤potential row.prime ∧
      (row.prime∉oddFourSmallSpecial →
        windowValue oddFourSmallGate row.width (profileWeight oddFourSmallRows) row.prime≤row.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_1 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 j =
      (390625000/390262131:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 0 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^1*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 1 = (1:ℚ) := by
    have parity : ¬Odd (1+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 2 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^1*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 3 = (1:ℚ) := by
    have parity : ¬Odd (1+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 4 = (200000/199827:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^1*5^4-1)=true := by decide +kernel
    have parity : Odd (1+4:ℕ) := by decide
    have eq : ((2:ℕ)^1*5^4-1)=1249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1249≤30000 := by decide
    have prime : Nat.Prime 1249 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 5 = (1:ℚ) := by
    have parity : ¬Odd (1+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 6 = (15625/15624:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^1*5^6-1)=true := by decide +kernel
    have parity : Odd (1+6:ℕ) := by decide
    have eq : ((2:ℕ)^1*5^6-1)=31249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬31249≤30000 := by decide
    have allowed : permittedParent 1 ∅ 31249 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 7 = (1:ℚ) := by
    have parity : ¬Odd (1+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 1 8 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^1*5^8-1)=true := by decide +kernel
    have parity : Odd (1+8:ℕ) := by decide
    have eq : ((2:ℕ)^1*5^8-1)=781249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬781249≤30000 := by decide
    have allowed : permittedParent 1 ∅ 781249 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_2 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 j =
      (8437760000/7664451633:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 0 = (1:ℚ) := by
    have parity : ¬Odd (2+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 1 = (51200/46671:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^2*5^1-1)=true := by decide +kernel
    have parity : Odd (2+1:ℕ) := by decide
    have eq : ((2:ℕ)^2*5^1-1)=19 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 19≤30000 := by decide
    have prime : Nat.Prime 19 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 2 = (1:ℚ) := by
    have parity : ¬Odd (2+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 3 = (164800/164223:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^2*5^3-1)=true := by decide +kernel
    have parity : Odd (2+3:ℕ) := by decide
    have eq : ((2:ℕ)^2*5^3-1)=499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 499≤30000 := by decide
    have prime : Nat.Prime 499 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 4 = (1:ℚ) := by
    have parity : ¬Odd (2+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 5 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^2*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 6 = (1:ℚ) := by
    have parity : ¬Odd (2+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 7 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^2*5^7-1)=true := by decide +kernel
    have parity : Odd (2+7:ℕ) := by decide
    have eq : ((2:ℕ)^2*5^7-1)=312499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬312499≤30000 := by decide
    have allowed : permittedParent 1 ∅ 312499 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 2 8 = (1:ℚ) := by
    have parity : ¬Odd (2+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_3 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 j =
      (655360000000000000000/522597046365696582567:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 0 = (40960/32919:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^3*5^0-1)=true := by decide +kernel
    have parity : Odd (3+0:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^0-1)=7 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 7≤30000 := by decide
    have prime : Nat.Prime 7 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 1 = (1:ℚ) := by
    have parity : ¬Odd (3+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 2 = (128000/127029:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^3*5^2-1)=true := by decide +kernel
    have parity : Odd (3+2:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^2-1)=199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 199≤30000 := by decide
    have prime : Nat.Prime 199 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 3 = (1:ℚ) := by
    have parity : ¬Odd (3+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 4 = (80000/79983:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^3*5^4-1)=true := by decide +kernel
    have parity : Odd (3+4:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^4-1)=4999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 4999≤30000 := by decide
    have prime : Nat.Prime 4999 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 5 = (1:ℚ) := by
    have parity : ¬Odd (3+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 6 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^3*5^6-1)=true := by decide +kernel
    have parity : Odd (3+6:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^6-1)=124999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬124999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 124999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 7 = (1:ℚ) := by
    have parity : ¬Odd (3+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 3 8 = (1562500/1562499:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^3*5^8-1)=true := by decide +kernel
    have parity : Odd (3+8:ℕ) := by decide
    have eq : ((2:ℕ)^3*5^8-1)=3124999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3124999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3124999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_4 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 j =
      (640000000000000000/625597395980689899:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 0 = (1:ℚ) := by
    have parity : ¬Odd (4+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 1 = (320/313:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^4*5^1-1)=true := by decide +kernel
    have parity : Odd (4+1:ℕ) := by decide
    have eq : ((2:ℕ)^4*5^1-1)=79 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 79≤30000 := by decide
    have prime : Nat.Prime 79 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 2 = (1:ℚ) := by
    have parity : ¬Odd (4+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 3 = (128000/127923:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^4*5^3-1)=true := by decide +kernel
    have parity : Odd (4+3:ℕ) := by decide
    have eq : ((2:ℕ)^4*5^3-1)=1999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1999≤30000 := by decide
    have prime : Nat.Prime 1999 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 4 = (1:ℚ) := by
    have parity : ¬Odd (4+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 5 = (25000/24999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^4*5^5-1)=true := by decide +kernel
    have parity : Odd (4+5:ℕ) := by decide
    have eq : ((2:ℕ)^4*5^5-1)=49999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬49999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 49999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 6 = (1:ℚ) := by
    have parity : ¬Odd (4+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 7 = (625000/624999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^4*5^7-1)=true := by decide +kernel
    have parity : Odd (4+7:ℕ) := by decide
    have eq : ((2:ℕ)^4*5^7-1)=1249999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1249999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1249999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 4 8 = (1:ℚ) := by
    have parity : ¬Odd (4+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_5 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 j =
      (1024000000000/975431093931:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 0 = (163840/156069:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^5*5^0-1)=true := by decide +kernel
    have parity : Odd (5+0:ℕ) := by decide
    have eq : ((2:ℕ)^5*5^0-1)=31 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 31≤30000 := by decide
    have prime : Nat.Prime 31 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 1 = (1:ℚ) := by
    have parity : ¬Odd (5+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 2 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^5*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 3 = (1:ℚ) := by
    have parity : ¬Odd (5+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 4 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^5*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 5 = (1:ℚ) := by
    have parity : ¬Odd (5+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 6 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^5*5^6-1)=true := by decide +kernel
    have parity : Odd (5+6:ℕ) := by decide
    have eq : ((2:ℕ)^5*5^6-1)=499999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬499999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 499999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 7 = (1:ℚ) := by
    have parity : ¬Odd (5+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 5 8 = (6250000/6249999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^5*5^8-1)=true := by decide +kernel
    have parity : Odd (5+8:ℕ) := by decide
    have eq : ((2:ℕ)^5*5^8-1)=12499999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬12499999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 12499999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_6 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 j =
      (250000000000/249997400001:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 0 = (1:ℚ) := by
    have parity : ¬Odd (6+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 1 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^6*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 2 = (1:ℚ) := by
    have parity : ¬Odd (6+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 3 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^6*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 4 = (1:ℚ) := by
    have parity : ¬Odd (6+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 5 = (100000/99999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^6*5^5-1)=true := by decide +kernel
    have parity : Odd (6+5:ℕ) := by decide
    have eq : ((2:ℕ)^6*5^5-1)=199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬199999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 199999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 6 = (1:ℚ) := by
    have parity : ¬Odd (6+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 7 = (2500000/2499999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^6*5^7-1)=true := by decide +kernel
    have parity : Odd (6+7:ℕ) := by decide
    have eq : ((2:ℕ)^6*5^7-1)=4999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬4999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 4999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 6 8 = (1:ℚ) := by
    have parity : ¬Odd (6+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_7 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 j =
      (1280000000/1269208269:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 0 = (32000/31731:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^7*5^0-1)=true := by decide +kernel
    have parity : Odd (7+0:ℕ) := by decide
    have eq : ((2:ℕ)^7*5^0-1)=127 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 127≤30000 := by decide
    have prime : Nat.Prime 127 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 1 = (1:ℚ) := by
    have parity : ¬Odd (7+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 2 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^7*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 3 = (1:ℚ) := by
    have parity : ¬Odd (7+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 4 = (40000/39999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^7*5^4-1)=true := by decide +kernel
    have parity : Odd (7+4:ℕ) := by decide
    have eq : ((2:ℕ)^7*5^4-1)=79999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬79999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 79999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 5 = (1:ℚ) := by
    have parity : ¬Odd (7+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 6 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^7*5^6-1)=true := by decide +kernel
    have parity : Odd (7+6:ℕ) := by decide
    have eq : ((2:ℕ)^7*5^6-1)=1999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 7 = (1:ℚ) := by
    have parity : ¬Odd (7+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 7 8 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^7*5^8-1)=true := by decide +kernel
    have parity : Odd (7+8:ℕ) := by decide
    have eq : ((2:ℕ)^7*5^8-1)=49999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬49999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 49999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_8 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 j =
      (655360000000000000/654442298445763611:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 0 = (1:ℚ) := by
    have parity : ¬Odd (8+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 1 = (163840/163611:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^8*5^1-1)=true := by decide +kernel
    have parity : Odd (8+1:ℕ) := by decide
    have eq : ((2:ℕ)^8*5^1-1)=1279 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1279≤30000 := by decide
    have prime : Nat.Prime 1279 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 2 = (1:ℚ) := by
    have parity : ¬Odd (8+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 3 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^8*5^3-1)=true := by decide +kernel
    have parity : Odd (8+3:ℕ) := by decide
    have eq : ((2:ℕ)^8*5^3-1)=31999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬31999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 31999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 4 = (1:ℚ) := by
    have parity : ¬Odd (8+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 5 = (400000/399999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^8*5^5-1)=true := by decide +kernel
    have parity : Odd (8+5:ℕ) := by decide
    have eq : ((2:ℕ)^8*5^5-1)=799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬799999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 799999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 6 = (1:ℚ) := by
    have parity : ¬Odd (8+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 7 = (10000000/9999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^8*5^7-1)=true := by decide +kernel
    have parity : Odd (8+7:ℕ) := by decide
    have eq : ((2:ℕ)^8*5^7-1)=19999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬19999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 19999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 8 8 = (1:ℚ) := by
    have parity : ¬Odd (8+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_9 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 j =
      (12800000000000/12798899872011:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 0 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^9*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 1 = (1:ℚ) := by
    have parity : ¬Odd (9+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 2 = (128000/127989:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^9*5^2-1)=true := by decide +kernel
    have parity : Odd (9+2:ℕ) := by decide
    have eq : ((2:ℕ)^9*5^2-1)=12799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 12799≤30000 := by decide
    have prime : Nat.Prime 12799 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 3 = (1:ℚ) := by
    have parity : ¬Odd (9+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 4 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^9*5^4-1)=true := by decide +kernel
    have parity : Odd (9+4:ℕ) := by decide
    have eq : ((2:ℕ)^9*5^4-1)=319999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬319999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 319999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 5 = (1:ℚ) := by
    have parity : ¬Odd (9+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 6 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^9*5^6-1)=true := by decide +kernel
    have parity : Odd (9+6:ℕ) := by decide
    have eq : ((2:ℕ)^9*5^6-1)=7999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬7999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 7999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 7 = (1:ℚ) := by
    have parity : ¬Odd (9+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 9 8 = (100000000/99999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^9*5^8-1)=true := by decide +kernel
    have parity : Odd (9+8:ℕ) := by decide
    have eq : ((2:ℕ)^9*5^8-1)=199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬199999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 199999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_10 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 j =
      (2560000000000/2559479936013:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 0 = (1:ℚ) := by
    have parity : ¬Odd (10+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 1 = (64000/63987:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^10*5^1-1)=true := by decide +kernel
    have parity : Odd (10+1:ℕ) := by decide
    have eq : ((2:ℕ)^10*5^1-1)=5119 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 5119≤30000 := by decide
    have prime : Nat.Prime 5119 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 2 = (1:ℚ) := by
    have parity : ¬Odd (10+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 3 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^10*5^3-1)=true := by decide +kernel
    have parity : Odd (10+3:ℕ) := by decide
    have eq : ((2:ℕ)^10*5^3-1)=127999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬127999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 127999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 4 = (1:ℚ) := by
    have parity : ¬Odd (10+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 5 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^10*5^5-1)=true := by decide +kernel
    have parity : Odd (10+5:ℕ) := by decide
    have eq : ((2:ℕ)^10*5^5-1)=3199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3199999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3199999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 6 = (1:ℚ) := by
    have parity : ¬Odd (10+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 7 = (40000000/39999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^10*5^7-1)=true := by decide +kernel
    have parity : Odd (10+7:ℕ) := by decide
    have eq : ((2:ℕ)^10*5^7-1)=79999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬79999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 79999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 10 8 = (1:ℚ) := by
    have parity : ¬Odd (10+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_11 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 j =
      (163840000000000000000/163833589350816025599:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 0 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^11*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 1 = (1:ℚ) := by
    have parity : ¬Odd (11+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 2 = (25600/25599:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^11*5^2-1)=true := by decide +kernel
    have parity : Odd (11+2:ℕ) := by decide
    have eq : ((2:ℕ)^11*5^2-1)=51199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬51199≤30000 := by decide
    have allowed : permittedParent 1 ∅ 51199 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 3 = (1:ℚ) := by
    have parity : ¬Odd (11+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 4 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^11*5^4-1)=true := by decide +kernel
    have parity : Odd (11+4:ℕ) := by decide
    have eq : ((2:ℕ)^11*5^4-1)=1279999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1279999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1279999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 5 = (1:ℚ) := by
    have parity : ¬Odd (11+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 6 = (16000000/15999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^11*5^6-1)=true := by decide +kernel
    have parity : Odd (11+6:ℕ) := by decide
    have eq : ((2:ℕ)^11*5^6-1)=31999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬31999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 31999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 7 = (1:ℚ) := by
    have parity : ¬Odd (11+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 11 8 = (400000000/399999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^11*5^8-1)=true := by decide +kernel
    have parity : Odd (11+8:ℕ) := by decide
    have eq : ((2:ℕ)^11*5^8-1)=799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬799999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 799999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_12 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 j =
      (29360128000000000/29358370331153919:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 0 = (1:ℚ) := by
    have parity : ¬Odd (12+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 1 = (17920/17919:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^12*5^1-1)=true := by decide +kernel
    have parity : Odd (12+1:ℕ) := by decide
    have eq : ((2:ℕ)^12*5^1-1)=20479 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 20479≤30000 := by decide
    have prime : Nat.Prime 20479 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 2 = (1:ℚ) := by
    have parity : ¬Odd (12+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 3 = (256000/255999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^12*5^3-1)=true := by decide +kernel
    have parity : Odd (12+3:ℕ) := by decide
    have eq : ((2:ℕ)^12*5^3-1)=511999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬511999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 511999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 4 = (1:ℚ) := by
    have parity : ¬Odd (12+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 5 = (6400000/6399999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^12*5^5-1)=true := by decide +kernel
    have parity : Odd (12+5:ℕ) := by decide
    have eq : ((2:ℕ)^12*5^5-1)=12799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬12799999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 12799999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 6 = (1:ℚ) := by
    have parity : ¬Odd (12+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 7 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^12*5^7-1)=true := by decide +kernel
    have parity : Odd (12+7:ℕ) := by decide
    have eq : ((2:ℕ)^12*5^7-1)=319999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬319999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 319999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 12 8 = (1:ℚ) := by
    have parity : ¬Odd (12+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_13 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 j =
      (26843545600000000000/26838455656873123809:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 0 = (163840/163809:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^13*5^0-1)=true := by decide +kernel
    have parity : Odd (13+0:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^0-1)=8191 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 8191≤30000 := by decide
    have prime : Nat.Prime 8191 := by norm_num
    simp only [if_pos parity,eq,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 1 = (1:ℚ) := by
    have parity : ¬Odd (13+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 2 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^13*5^2-1)=true := by decide +kernel
    have parity : Odd (13+2:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^2-1)=204799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬204799≤30000 := by decide
    have allowed : permittedParent 1 ∅ 204799 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 3 = (1:ℚ) := by
    have parity : ¬Odd (13+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 4 = (2560000/2559999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^13*5^4-1)=true := by decide +kernel
    have parity : Odd (13+4:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^4-1)=5119999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬5119999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 5119999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 5 = (1:ℚ) := by
    have parity : ¬Odd (13+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 6 = (64000000/63999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^13*5^6-1)=true := by decide +kernel
    have parity : Odd (13+6:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^6-1)=127999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬127999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 127999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 7 = (1:ℚ) := by
    have parity : ¬Odd (13+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 13 8 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^13*5^8-1)=true := by decide +kernel
    have parity : Odd (13+8:ℕ) := by decide
    have eq : ((2:ℕ)^13*5^8-1)=3199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3199999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3199999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_14 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 j =
      (1073741824000000000/1073714519107624959:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 0 = (1:ℚ) := by
    have parity : ¬Odd (14+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 1 = (40960/40959:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^14*5^1-1)=true := by decide +kernel
    have parity : Odd (14+1:ℕ) := by decide
    have eq : ((2:ℕ)^14*5^1-1)=81919 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬81919≤30000 := by decide
    have allowed : permittedParent 1 ∅ 81919 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 2 = (1:ℚ) := by
    have parity : ¬Odd (14+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 3 = (1024000/1023999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^14*5^3-1)=true := by decide +kernel
    have parity : Odd (14+3:ℕ) := by decide
    have eq : ((2:ℕ)^14*5^3-1)=2047999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬2047999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 2047999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 4 = (1:ℚ) := by
    have parity : ¬Odd (14+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 5 = (25600000/25599999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^14*5^5-1)=true := by decide +kernel
    have parity : Odd (14+5:ℕ) := by decide
    have eq : ((2:ℕ)^14*5^5-1)=51199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬51199999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 51199999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 6 = (1:ℚ) := by
    have parity : ¬Odd (14+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 7 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^14*5^7-1)=true := by decide +kernel
    have parity : Odd (14+7:ℕ) := by decide
    have eq : ((2:ℕ)^14*5^7-1)=1279999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1279999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1279999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 14 8 = (1:ℚ) := by
    have parity : ¬Odd (14+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_15 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 j =
      (26843545600000000000000/26843477438372106649599:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 0 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^15*5^0-1)=true := by decide +kernel
    have parity : Odd (15+0:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^0-1)=32767 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬32767≤30000 := by decide
    have allowed : permittedParent 1 ∅ 32767 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 1 = (1:ℚ) := by
    have parity : ¬Odd (15+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 2 = (409600/409599:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^15*5^2-1)=true := by decide +kernel
    have parity : Odd (15+2:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^2-1)=819199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬819199≤30000 := by decide
    have allowed : permittedParent 1 ∅ 819199 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 3 = (1:ℚ) := by
    have parity : ¬Odd (15+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 4 = (10240000/10239999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^15*5^4-1)=true := by decide +kernel
    have parity : Odd (15+4:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^4-1)=20479999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬20479999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 20479999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 5 = (1:ℚ) := by
    have parity : ¬Odd (15+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 6 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^15*5^6-1)=true := by decide +kernel
    have parity : Odd (15+6:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^6-1)=511999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬511999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 511999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 7 = (1:ℚ) := by
    have parity : ¬Odd (15+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 15 8 = (6400000000/6399999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^15*5^8-1)=true := by decide +kernel
    have parity : Odd (15+8:ℕ) := by decide
    have eq : ((2:ℕ)^15*5^8-1)=12799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬12799999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 12799999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_16 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 j =
      (1073741824000000000000000/1073741550950812266495999:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 0 = (1:ℚ) := by
    have parity : ¬Odd (16+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 1 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^16*5^1-1)=true := by decide +kernel
    have parity : Odd (16+1:ℕ) := by decide
    have eq : ((2:ℕ)^16*5^1-1)=327679 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬327679≤30000 := by decide
    have allowed : permittedParent 1 ∅ 327679 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 2 = (1:ℚ) := by
    have parity : ¬Odd (16+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 3 = (4096000/4095999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^16*5^3-1)=true := by decide +kernel
    have parity : Odd (16+3:ℕ) := by decide
    have eq : ((2:ℕ)^16*5^3-1)=8191999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬8191999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 8191999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 4 = (1:ℚ) := by
    have parity : ¬Odd (16+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 5 = (102400000/102399999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^16*5^5-1)=true := by decide +kernel
    have parity : Odd (16+5:ℕ) := by decide
    have eq : ((2:ℕ)^16*5^5-1)=204799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬204799999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 204799999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 6 = (1:ℚ) := by
    have parity : ¬Odd (16+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 7 = (2560000000/2559999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^16*5^7-1)=true := by decide +kernel
    have parity : Odd (16+7:ℕ) := by decide
    have eq : ((2:ℕ)^16*5^7-1)=5119999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬5119999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 5119999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 16 8 = (1:ℚ) := by
    have parity : ¬Odd (16+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_17 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 j =
      (562949953421312000000000000000/562941019322842226691042495693:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 0 = (65536/65535:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^17*5^0-1)=true := by decide +kernel
    have parity : Odd (17+0:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^0-1)=131071 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬131071≤30000 := by decide
    have allowed : permittedParent 1 ∅ 131071 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 1 = (1:ℚ) := by
    have parity : ¬Odd (17+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 2 = (1638400/1638399:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^17*5^2-1)=true := by decide +kernel
    have parity : Odd (17+2:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^2-1)=3276799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3276799≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3276799 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 3 = (1:ℚ) := by
    have parity : ¬Odd (17+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 4 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^17*5^4-1)=true := by decide +kernel
    have parity : Odd (17+4:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^4-1)=81919999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬81919999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 81919999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 5 = (1:ℚ) := by
    have parity : ¬Odd (17+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 6 = (1024000000/1023999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^17*5^6-1)=true := by decide +kernel
    have parity : Odd (17+6:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^6-1)=2047999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬2047999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 2047999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 7 = (1:ℚ) := by
    have parity : ¬Odd (17+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 17 8 = (25600000000/25599999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^17*5^8-1)=true := by decide +kernel
    have parity : Odd (17+8:ℕ) := by decide
    have eq : ((2:ℕ)^17*5^8-1)=51199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬51199999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 51199999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_18 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 j =
      (2748779069440000000000000/2748774868156688794255359:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 0 = (1:ℚ) := by
    have parity : ¬Odd (18+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 1 = (655360/655359:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^18*5^1-1)=true := by decide +kernel
    have parity : Odd (18+1:ℕ) := by decide
    have eq : ((2:ℕ)^18*5^1-1)=1310719 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬1310719≤30000 := by decide
    have allowed : permittedParent 1 ∅ 1310719 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 2 = (1:ℚ) := by
    have parity : ¬Odd (18+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 3 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^18*5^3-1)=true := by decide +kernel
    have parity : Odd (18+3:ℕ) := by decide
    have eq : ((2:ℕ)^18*5^3-1)=32767999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬32767999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 32767999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 4 = (1:ℚ) := by
    have parity : ¬Odd (18+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 5 = (409600000/409599999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^18*5^5-1)=true := by decide +kernel
    have parity : Odd (18+5:ℕ) := by decide
    have eq : ((2:ℕ)^18*5^5-1)=819199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬819199999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 819199999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 6 = (1:ℚ) := by
    have parity : ¬Odd (18+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 7 = (10240000000/10239999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^18*5^7-1)=true := by decide +kernel
    have parity : Odd (18+7:ℕ) := by decide
    have eq : ((2:ℕ)^18*5^7-1)=20479999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬20479999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 20479999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 18 8 = (1:ℚ) := by
    have parity : ¬Odd (18+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_19 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 j =
      (42949672960000/42949508857857:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 0 = (262144/262143:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^19*5^0-1)=true := by decide +kernel
    have parity : Odd (19+0:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^0-1)=524287 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬524287≤30000 := by decide
    have allowed : permittedParent 1 ∅ 524287 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 1 = (1:ℚ) := by
    have parity : ¬Odd (19+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 2 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^19*5^2-1)=true := by decide +kernel
    have parity : Odd (19+2:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^2-1)=13107199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬13107199≤30000 := by decide
    have allowed : permittedParent 1 ∅ 13107199 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 3 = (1:ℚ) := by
    have parity : ¬Odd (19+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 4 = (163840000/163839999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^19*5^4-1)=true := by decide +kernel
    have parity : Odd (19+4:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^4-1)=327679999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬327679999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 327679999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 5 = (1:ℚ) := by
    have parity : ¬Odd (19+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 6 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^19*5^6-1)=true := by decide +kernel
    have parity : Odd (19+6:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^6-1)=8191999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬8191999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 8191999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 7 = (1:ℚ) := by
    have parity : ¬Odd (19+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 19 8 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^19*5^8-1)=true := by decide +kernel
    have parity : Odd (19+8:ℕ) := by decide
    have eq : ((2:ℕ)^19*5^8-1)=204799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬204799999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 204799999999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem odd_four_small487_root_20 :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 j =
      (40960000000/40959999999:ℚ) := by
  have c0 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 0 = (1:ℚ) := by
    have parity : ¬Odd (20+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 1 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^20*5^1-1)=true := by decide +kernel
    have parity : Odd (20+1:ℕ) := by decide
    have eq : ((2:ℕ)^20*5^1-1)=5242879 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬5242879≤30000 := by decide
    have allowed : permittedParent 1 ∅ 5242879 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 2 = (1:ℚ) := by
    have parity : ¬Odd (20+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 3 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^20*5^3-1)=true := by decide +kernel
    have parity : Odd (20+3:ℕ) := by decide
    have eq : ((2:ℕ)^20*5^3-1)=131071999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬131071999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 131071999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 4 = (1:ℚ) := by
    have parity : ¬Odd (20+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 5 = (1:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^20*5^5-1)=true := by decide +kernel
    have parity : Odd (20+5:ℕ) := by decide
    have eq : ((2:ℕ)^20*5^5-1)=3276799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬3276799999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 3276799999 = false := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 6 = (1:ℚ) := by
    have parity : ¬Odd (20+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 7 = (40960000000/40959999999:ℚ) := by
    have keep : oddFourSmallKeep ((2:ℕ)^20*5^7-1)=true := by decide +kernel
    have parity : Odd (20+7:ℕ) := by decide
    have eq : ((2:ℕ)^20*5^7-1)=81919999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : ¬81919999999≤30000 := by decide
    have allowed : permittedParent 1 ∅ 81919999999 = true := by decide +kernel
    simp only [if_pos parity,eq,if_neg small,allowed,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows 20 8 = (1:ℚ) := by
    have parity : ¬Odd (20+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

private theorem small487RowsChecked :
    directedProfileOK oddFourSmallSpecial (fun _ => oddFourSmallGate) oddFourSmallRows = true := by
  apply List.all_eq_true.mpr
  intro row mem
  simp only [oddFourSmallRows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decide_eq_true odd_four_small487_row_0
  · exact decide_eq_true odd_four_small487_row_1
  · exact decide_eq_true odd_four_small487_row_2
  · exact decide_eq_true odd_four_small487_row_3
  · exact decide_eq_true odd_four_small487_row_4
  · exact decide_eq_true odd_four_small487_row_5
  · exact decide_eq_true odd_four_small487_row_6
  · exact decide_eq_true odd_four_small487_row_7
  · exact decide_eq_true odd_four_small487_row_8
  · exact decide_eq_true odd_four_small487_row_9
  · exact decide_eq_true odd_four_small487_row_10
  · exact decide_eq_true odd_four_small487_row_11
  · exact decide_eq_true odd_four_small487_row_12
  · exact decide_eq_true odd_four_small487_row_13
  · exact decide_eq_true odd_four_small487_row_14
  · exact decide_eq_true odd_four_small487_row_15
  · exact decide_eq_true odd_four_small487_row_16
  · exact decide_eq_true odd_four_small487_row_17
  · exact decide_eq_true odd_four_small487_row_18
  · exact decide_eq_true odd_four_small487_row_19
  · exact decide_eq_true odd_four_small487_row_20
  · exact decide_eq_true odd_four_small487_row_21
  · exact decide_eq_true odd_four_small487_row_22
  · exact decide_eq_true odd_four_small487_row_23
  · exact decide_eq_true odd_four_small487_row_24
  · exact decide_eq_true odd_four_small487_row_25
  · exact decide_eq_true odd_four_small487_row_26
  · exact decide_eq_true odd_four_small487_row_27
  · exact decide_eq_true odd_four_small487_row_28
  · exact decide_eq_true odd_four_small487_row_29
  · exact decide_eq_true odd_four_small487_row_30
  · exact decide_eq_true odd_four_small487_row_31
  · exact decide_eq_true odd_four_small487_row_32
  · exact decide_eq_true odd_four_small487_row_33
  · exact decide_eq_true odd_four_small487_row_34
  · exact decide_eq_true odd_four_small487_row_35
  · exact decide_eq_true odd_four_small487_row_36
  · exact decide_eq_true odd_four_small487_row_37
  · exact decide_eq_true odd_four_small487_row_38
  · exact decide_eq_true odd_four_small487_row_39
  · exact decide_eq_true odd_four_small487_row_40
  · exact decide_eq_true odd_four_small487_row_41
  · exact decide_eq_true odd_four_small487_row_42
  · exact decide_eq_true odd_four_small487_row_43
  · exact decide_eq_true odd_four_small487_row_44
  · exact decide_eq_true odd_four_small487_row_45
  · exact decide_eq_true odd_four_small487_row_46
  · exact decide_eq_true odd_four_small487_row_47

private theorem small487RootRow (i : Fin 20) :
    ∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows (i.val+1) j =
      oddFourSmallRootCaps[i.val]! := by
  fin_cases i
  · exact odd_four_small487_root_1
  · exact odd_four_small487_root_2
  · exact odd_four_small487_root_3
  · exact odd_four_small487_root_4
  · exact odd_four_small487_root_5
  · exact odd_four_small487_root_6
  · exact odd_four_small487_root_7
  · exact odd_four_small487_root_8
  · exact odd_four_small487_root_9
  · exact odd_four_small487_root_10
  · exact odd_four_small487_root_11
  · exact odd_four_small487_root_12
  · exact odd_four_small487_root_13
  · exact odd_four_small487_root_14
  · exact odd_four_small487_root_15
  · exact odd_four_small487_root_16
  · exact odd_four_small487_root_17
  · exact odd_four_small487_root_18
  · exact odd_four_small487_root_19
  · exact odd_four_small487_root_20

private theorem small487RootRectangle :
    directedRootRectangle oddFourSmallKeep oddFourSmallRows =
      ∏ i ∈ Finset.Icc (1:ℕ) 20, oddFourSmallRootCaps[i-1]! := by
  unfold directedRootRectangle
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
  have row := small487RootRow ⟨i-1,by omega⟩
  change (∏ j ∈ Finset.range 9, directedRootFilteredFactor oddFourSmallKeep oddFourSmallRows (i-1+1) j) =
    oddFourSmallRootCaps[i-1]! at row
  simpa only [show i-1+1=i by omega] using row


set_option maxRecDepth 18000 in
set_option maxHeartbeats 1900000 in
theorem five_odd_four_has_487_of_997 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2) (a_min : 20≤a) (e_min : 284≤e)
    (core : oddFourCore⊆P) (hp997 : 997∈P) (no313 : ∀ p∈P, ¬313∣p+1)
    (four : 4∣e) (noThree : ¬3∣e) : 487∈P := by
  by_contra missing
  obtain ⟨close,_,unique,_,_,_,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) balance
  have s499 (p : ℕ) (hp : p∈P) (div : 499∣p+1) : p=997 :=
    unique 499 (by decide) (by decide) (by decide) p hp 997 hp997 div (by decide)
  obtain ⟨r,hr,k,shift,_,shape⟩ :=
    Erdos1052.ForcedCore.five_odd_four_next_997 prime balance no2mod3 core odd four hp997
  have s997 (p : ℕ) (hp : p∈P) (div : 997∣p+1) : p=1993 ∨ 121633≤p := by
    have same := unique 997 (by decide +kernel) (by decide) (by decide) p hp r hr div ⟨k,shift⟩
    simpa only [same] using shape
  have s1993 (p : ℕ) (hp : p∈P) (div : 1993∣p+1) : 1642231≤p := by
    have isprime : Nat.Prime 1993 := by norm_num
    have hp1993 := close 1993 isprime (by decide) (by decide) p hp div
    obtain ⟨t,ht,j,shift,_,shape⟩ :=
      Erdos1052.ForcedCore.five_odd_four_next_1993_sharper prime balance no2mod3 core odd noThree hp997 hp1993
    have same := unique 1993 isprime (by decide) (by decide) p hp t ht div ⟨j,shift⟩
    omega
  have slotCap : ∀ s∈oddFourSlots,
      abundance s.2*profileWeight oddFourSmallRows s.2≤profileWeight oddFourSmallRows s.1 := by
    decide +kernel
  have cap499 : abundance 997*profileWeight oddFourSmallRows 997≤profileWeight oddFourSmallRows 499 := by
    decide +kernel
  have cap997small : abundance 1993*profileWeight oddFourSmallRows 1993≤profileWeight oddFourSmallRows 997 := by
    decide +kernel
  have cap997large : terminalFactor 121633≤profileWeight oddFourSmallRows 997 := by decide +kernel
  have cap1993 : terminalFactor 1642231≤profileWeight oddFourSmallRows 1993 := by decide +kernel
  have gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight oddFourSmallRows 3)*
      directedRootRectangle oddFourSmallKeep oddFourSmallRows/(1-directedRootTailLoss)) < 2 := by
    rw [small487RootRectangle]
    decide +kernel
  exact five_odd_four_small_excludes small487RowsChecked slotCap cap499 cap997small cap997large cap1993 gap
    prime balance odd no2mod3 a_min e_min core missing no313 s499 s997 s1993


set_option maxRecDepth 14000 in
private theorem small_997_cofactor {k : ℕ} (pp : (997*k-1).Prime) (lo : 122≤k) (m : k%6=2)
    (out : ∀ d∈({61,7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) :
    k=200 ∨ 326≤k := by
  by_cases h : k<326
  · have cert : ∀ (i : Fin 326), ((122 : ℕ) ≤ i.val) → (i.val % 6 = 2) →
        (∀ d∈({61,7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣i.val) →
        i.val=200 ∨ ∃ d∈({5,7,11,13,73}:Finset ℕ), 1<d ∧ d<997*i.val-1 ∧ d∣997*i.val-1 := by
      decide +kernel
    rcases cert ⟨k,h⟩ lo m out with first|⟨d,_,more,less,div⟩
    · exact Or.inl first
    · change d<997*k-1 at less
      change d∣997*k-1 at div
      rcases (Nat.dvd_prime pp).mp div with one|all <;> omega
  · exact Or.inr (by omega)

set_option maxRecDepth 14000 in
theorem five_odd_four_next_997_sharper {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2) (a_min : 20≤a) (e_min : 284≤e)
    (core : oddFourCore⊆P) (hp997 : 997∈P) (no313 : ∀ p∈P, ¬313∣p+1)
    (four : 4∣e) (noThree : ¬3∣e) :
    ∃ r∈P, ∃ k : ℕ, r+1=997*k ∧ k%6=2 ∧ (r=1993 ∨ r=199399 ∨ 325021≤r) := by
  have hp487 := five_odd_four_has_487_of_997 prime balance odd no2mod3 a_min e_min core hp997 no313 four noThree
  obtain ⟨r,hr,k,shift,mod6,shape⟩ :=
    Erdos1052.ForcedCore.five_odd_four_next_997 prime balance no2mod3 core odd four hp997
  refine ⟨r,hr,k,shift,mod6,?_⟩
  rcases shape with exact1993|big
  · exact Or.inl exact1993
  have lo : 122≤k := by omega
  have prev := Erdos1052.ForcedCore.five_odd_shift_exclusions prime balance no2mod3 core hr (by omega) shift
  obtain ⟨_,_,unique,_,_,_,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) balance
  have out61 : ¬61∣k := by
    intro d
    have rd : 61∣r+1 := shift ▸ dvd_mul_of_dvd_right d 997
    have eq := unique 61 (by decide) (by decide) (by decide) r hr 487 hp487 rd (by decide)
    omega
  have rp : (997*k-1).Prime := (show r=997*k-1 by omega) ▸ (prime r hr).1
  refine Or.inr ?_
  have result := small_997_cofactor rp lo mod6 (by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl|rest
    · exact out61
    · exact prev d rest)
  rcases result with first|greater
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end Erdos1052.OddFourSupport
