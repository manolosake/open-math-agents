import research.erdos142.FourBlocks

/-!
# Five-block equality for progression-free subsets of [1, 5k]

For k ≥ 2, the maximum is 5k − 5 exactly when k ≥ 7 and k ≠ 10.
At the exceptional length k = 10, the maximum is 44.

The positive cases use a modulus coprime to 30 or five explicitly spaced holes.
For each excluded length, a finite tree certifies that five holes cannot meet
every progression. The kernel checks the tree using the proved soundness lemma.
In the tables, each child pair records a hole position and a zero-based node index.

This extends the initial-range work in team notes #174560, #178207 and #183755.
The imported file credits the modular argument to @zeemy23 and the interval
lemmas in lower.R3 to @mucoucah. For the classical mixed van der Waerden
context see Landman, Robertson and Culver, *Some New Exact van der Waerden
Numbers* (https://arxiv.org/abs/math/0507019).

The file uses formal-conjectures at 9097e2f90e66 and Lean 4.33.1. Compile its
sibling FourBlocks.lean first, keeping the repository root on LEAN_PATH.
-/

-- uses note #178207

namespace Erdos142.FixedRatio

/-- In every six successive integers at least one is coprime to 30. -/
private theorem five_block_modulus {k : ℕ} (hk : 36 ≤ k) :
    ∃ m, 2 ≤ m ∧ m ≤ k ∧ k ≤ m+5 ∧ 5 < m.minFac := by
  have wheel : ∀ r : Fin 30, ∃ t : Fin 6,
      (r.val+30-t.val)%2 = 1 ∧ (r.val+30-t.val)%3 ≠ 0 ∧ (r.val+30-t.val)%5 ≠ 0 := by
    decide
  obtain ⟨t, h2, h3, h5⟩ := wheel ⟨k%30, Nat.mod_lt _ (by decide)⟩
  dsimp only at h2 h3 h5
  have hrem := Nat.div_add_mod k 30
  have ht := t.isLt
  let m := k-t.val
  have hm2 : m%2 = 1 := by dsimp [m]; omega
  have hm3 : m%3 ≠ 0 := by dsimp [m]; omega
  have hm5 : m%5 ≠ 0 := by dsimp [m]; omega
  refine ⟨m, by dsimp [m]; omega, by dsimp [m]; omega, by dsimp [m]; omega, ?_⟩
  apply Or.resolve_left (Nat.le_minFac'.2 ?_) (by dsimp [m]; omega : m ≠ 1)
  intro p hp hdiv
  by_contra! hsmall
  interval_cases p <;> omega

/-- The five disjoint blocks give the exact upper bound for all k ≥ 36. -/
theorem five_blocks_of_thirty_six {k : ℕ} (hk : 36 ≤ k) : r k (5*k) = 5*k - 5 := by
  obtain ⟨m, hm, hle, hgap, hp⟩ := five_block_modulus hk
  exact exact_of_modulus hm hle hp le_rfl (by omega)

end Erdos142.FixedRatio

namespace Erdos142.FixedRatio

open Erdos142.PrimeWindow OMA.R_Erdos142_erdos_142_variants_lower_R3

private def smallFiveStep (k : ℕ) : ℕ :=
  if 31 ≤ k then 31 else if 29 ≤ k then 29 else if 23 ≤ k then 23 else
  if 19 ≤ k then 19 else if 17 ≤ k then 17 else if 13 ≤ k then 13 else
  if 11 ≤ k then 11 else 7

private def smallFiveHole (k j : ℕ) : ℕ :=
  1 + 4 * (k - smallFiveStep k) + j * smallFiveStep k

private abbrev fiveCertificate (k : ℕ) : Prop :=
  ∀ d : Fin 6, 0 < d.val → ∀ a : Fin (5*k+1), 0 < a.val →
    a.val+(k-1)*d.val ≤ 5*k → ∃ j : Fin 5,
      let h := smallFiveHole k j.val
      a.val ≤ h ∧ h ≤ a.val+(k-1)*d.val ∧ d.val ∣ h-a.val

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem smallFiveCertificate : ∀ t : Fin 29, let k := t.val+7
    k ≠ 10 → fiveCertificate k := by decide

private theorem five_holes_lower {k : ℕ} (hk : 7 ≤ k) (he : k ≠ 10) (hsmall : k < 36) :
    5*k - 5 ≤ r k (5*k) := by
  have checked := smallFiveCertificate ⟨k-7, by omega⟩
  dsimp only at checked
  rw [show k-7+7=k by omega] at checked
  let U := Finset.Icc 1 (5*k)
  let H := (Finset.range 5).image (smallFiveHole k)
  let S := U \ H
  have hc : H.card ≤ 5 := Finset.card_image_le.trans (le_of_eq (Finset.card_range 5))
  have hs := Finset.le_card_sdiff H U
  rw [show U.card = 5*k by simp [U, Nat.card_Icc]] at hs
  refine (show 5*k-5 ≤ S.card by dsimp only [S]; omega).trans (card_le_r Finset.sdiff_subset ?_)
  apply (apFree_iff (by omega : 1 < k)).2
  rintro ⟨a,d,hd,ht⟩
  have ha := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (ht 0 (by omega))).1
  have hend := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (ht (k-1) (by omega))).1
  simp only [Nat.zero_mul,Nat.add_zero] at ha
  have hd6 : d < 6 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (k-1) h
    omega
  obtain ⟨j, hlow, hhigh, i, hi⟩ := checked he ⟨d,hd6⟩ hd ⟨a,by omega⟩ ha.1 hend.2
  change smallFiveHole k j.val - a = d*i at hi
  change a ≤ smallFiveHole k j.val at hlow
  change smallFiveHole k j.val ≤ a+(k-1)*d at hhigh
  rw [Nat.mul_comm d i] at hi
  have hit : a+i*d = smallFiveHole k j.val := by omega
  have hi' := Nat.le_of_mul_le_mul_right (show i*d ≤ (k-1)*d by omega) hd
  have hmem : smallFiveHole k j.val ∈ H :=
    Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩
  exact (Finset.mem_sdiff.mp (ht i (by omega))).2 (hit ▸ hmem)

/-- Five deletions suffice for every k ≥ 7 except possibly k = 10. -/
theorem five_blocks_of_seven {k : ℕ} (hk : 7 ≤ k) (he : k ≠ 10) : r k (5*k) = 5*k-5 := by
  by_cases h : 36 ≤ k
  · exact five_blocks_of_thirty_six h
  apply le_antisymm _ (five_holes_lower hk he (by omega))
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer (k := k) (by omega) (5*k)
  simpa only [hcard, Nat.mul_div_cancel 5 (by omega : 0 < k)] using
    (show r k (5*k) ≤ 5*k - 5*k/k by rw [hcard]; exact block_bound (by omega) hS hf)

end Erdos142.FixedRatio

namespace Erdos142.FixedRatio

open Erdos142.PrimeWindow OMA.R_Erdos142_erdos_142_variants_lower_R3

private structure Pivot where
  start : ℕ
  step : ℕ
  children : List (ℕ × ℕ)
  deriving Inhabited

/-- Each node names one progression. A possible hole in it either conflicts with a
    previous choice in its block or leads to a child node. -/
private def verifyCover (k : ℕ) (table : Array Pivot) (fixed : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, idx =>
    let p := table[idx]?.getD default
    decide (0 < p.start ∧ 0 < p.step ∧ p.start+(k-1)*p.step ≤ 5*k) &&
    (List.range k).all fun i =>
      let x := p.start + i*p.step
      fixed.any (fun y => decide (x ≠ y ∧ (x-1)/k = (y-1)/k)) ||
      p.children.any (fun e => decide (e.1 = x) && verifyCover k table (x::fixed) fuel e.2)

private theorem verifyCover_sound {k : ℕ} {table : Array Pivot} {H : Finset ℕ}
    (huniq : Set.InjOn (fun x : ℕ => (x-1)/k) (↑H))
    (hhit : ∀ a d : ℕ, 0 < a → 0 < d → a+(k-1)*d ≤ 5*k → ∃ i < k, a+i*d ∈ H)
    (fuel idx : ℕ) (fixed : List ℕ) (hfixed : ∀ y ∈ fixed, y ∈ H)
    (h : verifyCover k table fixed fuel idx = true) : False := by
  induction fuel generalizing idx fixed with
  | zero => simp [verifyCover] at h
  | succ fuel ih =>
    let p := table[idx]?.getD default
    change (decide (0 < p.start ∧ 0 < p.step ∧ p.start+(k-1)*p.step ≤ 5*k) && _) = true at h
    obtain ⟨hvalid, hall⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ha, hd, hlast⟩ := of_decide_eq_true hvalid
    obtain ⟨i, hi, hx⟩ := hhit p.start p.step ha hd hlast
    have hxcase := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    rcases Bool.or_eq_true_iff.mp hxcase with hbad | hchild
    · obtain ⟨y, hy, hconf⟩ := List.any_eq_true.mp hbad
      obtain ⟨hne, heq⟩ := of_decide_eq_true hconf
      exact hne (huniq hx (hfixed y hy) heq)
    · obtain ⟨e, _, he⟩ := List.any_eq_true.mp hchild
      obtain ⟨_, rec⟩ := Bool.and_eq_true_iff.mp he
      apply ih e.2 _ _ rec
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hfixed y hy

/-- A verified finite obstruction rules out attaining the five-disjoint-block bound. -/
private theorem strict_of_cover {k : ℕ} (hk : 2 ≤ k) (table : Array Pivot)
    (cert : verifyCover k table [] 6 0 = true) : r k (5*k) < 5*k-5 := by
  classical
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer (k := k) (by omega) (5*k)
  by_contra! h
  let H := Finset.Icc 1 (5*k) \ S
  let block := fun x : ℕ => (x-1)/k
  have hsize : H.card ≤ 5 := by
    dsimp only [H]
    rw [Finset.card_sdiff_of_subset hS, Nat.card_Icc]
    omega
  have hmap : Finset.range 5 ⊆ H.image block := by
    intro j hj
    have hj' : j+1 ≤ 5 := Finset.mem_range.mp hj
    have hmax := Nat.mul_le_mul_right k hj'
    obtain ⟨i, hi, hn⟩ := block_hole hk hf (j*k)
    refine Finset.mem_image.mpr ⟨j*k+1+i, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul] at hmax
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hn⟩
    · dsimp only [block]
      rw [show j*k+1+i-1 = i+k*j by rw [Nat.mul_comm k]; omega]
      simp [Nat.add_mul_div_left, Nat.div_eq_of_lt hi, show 0 < k by omega]
  have hbound := Finset.card_mono hmap
  rw [Finset.card_range] at hbound
  have hu : Set.InjOn block (↑H) := Finset.card_image_iff.mp
    (le_antisymm Finset.card_image_le (hsize.trans hbound))
  apply verifyCover_sound (H := H) hu _ 6 0 [] (by simp) cert
  intro a d ha hd hlast
  obtain ⟨i, hi, hmiss⟩ := progression_hole a hk hd hf
  have hterm := Nat.mul_le_mul_right d (show i ≤ k-1 by omega)
  exact ⟨i, hi, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmiss⟩⟩

end Erdos142.FixedRatio

namespace Erdos142.FixedRatio

private def cover2 : Array Pivot := #[
  ⟨1, 1, [(1, 1), (2, 3)]⟩,
  ⟨2, 1, [(3, 2)]⟩,
  ⟨2, 2, []⟩,
  ⟨1, 2, [(3, 4)]⟩,
  ⟨1, 3, []⟩
]

set_option maxRecDepth 12000 in
private theorem five_strict_2 : r 2 (5*2) < 5*2-5 :=
  strict_of_cover (by decide) cover2 (by decide)

private def cover3 : Array Pivot := #[
  ⟨1, 1, [(1, 1), (2, 4), (3, 7)]⟩,
  ⟨2, 1, [(4, 2)]⟩,
  ⟨5, 1, [(7, 3)]⟩,
  ⟨2, 3, []⟩,
  ⟨1, 2, [(5, 5)]⟩,
  ⟨4, 2, [(8, 6)]⟩,
  ⟨1, 3, []⟩,
  ⟨2, 2, [(4, 8), (6, 10)]⟩,
  ⟨5, 1, [(7, 9)]⟩,
  ⟨2, 3, []⟩,
  ⟨1, 3, [(7, 11)]⟩,
  ⟨2, 3, []⟩
]

set_option maxRecDepth 12000 in
private theorem five_strict_3 : r 3 (5*3) < 5*3-5 :=
  strict_of_cover (by decide) cover3 (by decide)

private def cover4 : Array Pivot := #[
  ⟨1, 1, [(1, 1), (2, 3), (3, 7), (4, 11)]⟩,
  ⟨2, 1, [(5, 2)]⟩,
  ⟨2, 2, []⟩,
  ⟨3, 1, [(5, 4), (6, 6)]⟩,
  ⟨6, 1, [(9, 5)]⟩,
  ⟨4, 2, []⟩,
  ⟨1, 2, []⟩,
  ⟨2, 2, [(6, 8), (8, 10)]⟩,
  ⟨1, 3, [(10, 9)]⟩,
  ⟨5, 2, []⟩,
  ⟨4, 1, []⟩,
  ⟨1, 2, [(5, 12), (7, 14)]⟩,
  ⟨6, 1, [(9, 13)]⟩,
  ⟨6, 2, []⟩,
  ⟨2, 3, [(11, 15)]⟩,
  ⟨6, 2, []⟩
]

set_option maxRecDepth 12000 in
private theorem five_strict_4 : r 4 (5*4) < 5*4-5 :=
  strict_of_cover (by decide) cover4 (by decide)

private def cover5 : Array Pivot := #[
  ⟨1, 1, [(1, 1), (2, 6), (3, 12), (4, 20), (5, 29)]⟩,
  ⟨2, 1, [(6, 2)]⟩,
  ⟨7, 1, [(11, 3)]⟩,
  ⟨12, 1, [(16, 4)]⟩,
  ⟨17, 1, [(21, 5)]⟩,
  ⟨2, 5, []⟩,
  ⟨3, 1, [(6, 7), (7, 8)]⟩,
  ⟨1, 2, []⟩,
  ⟨4, 2, [(12, 9)]⟩,
  ⟨9, 2, [(17, 10)]⟩,
  ⟨14, 2, [(22, 11)]⟩,
  ⟨1, 5, []⟩,
  ⟨4, 1, [(6, 13), (7, 15), (8, 16)]⟩,
  ⟨7, 1, [(11, 14)]⟩,
  ⟨1, 3, []⟩,
  ⟨2, 2, []⟩,
  ⟨1, 3, [(13, 17)]⟩,
  ⟨6, 3, [(18, 18)]⟩,
  ⟨11, 3, [(23, 19)]⟩,
  ⟨1, 5, []⟩,
  ⟨1, 2, [(7, 21), (9, 24)]⟩,
  ⟨8, 1, [(11, 22), (12, 23)]⟩,
  ⟨6, 2, []⟩,
  ⟨2, 3, []⟩,
  ⟨6, 2, [(12, 25), (14, 26)]⟩,
  ⟨2, 3, []⟩,
  ⟨3, 4, [(19, 27)]⟩,
  ⟨8, 4, [(24, 28)]⟩,
  ⟨1, 5, []⟩,
  ⟨2, 2, [(6, 30), (8, 32), (10, 34)]⟩,
  ⟨7, 1, [(11, 31)]⟩,
  ⟨1, 3, []⟩,
  ⟨1, 3, [(13, 33)]⟩,
  ⟨3, 3, []⟩,
  ⟨3, 3, [(12, 35), (15, 36)]⟩,
  ⟨7, 2, []⟩,
  ⟨8, 3, [(17, 37), (20, 38)]⟩,
  ⟨12, 2, []⟩,
  ⟨1, 5, [(21, 39)]⟩,
  ⟨13, 3, []⟩
]

set_option maxRecDepth 12000 in
private theorem five_strict_5 : r 5 (5*5) < 5*5-5 :=
  strict_of_cover (by decide) cover5 (by decide)

private def cover6 : Array Pivot := #[
  ⟨1, 1, [(1, 1), (2, 3), (3, 7), (4, 14), (5, 24), (6, 35)]⟩,
  ⟨2, 1, [(7, 2)]⟩,
  ⟨2, 2, []⟩,
  ⟨3, 1, [(7, 4), (8, 6)]⟩,
  ⟨8, 1, [(13, 5)]⟩,
  ⟨4, 2, []⟩,
  ⟨1, 2, []⟩,
  ⟨4, 1, [(7, 8), (8, 9), (9, 13)]⟩,
  ⟨2, 2, []⟩,
  ⟨9, 1, [(13, 10), (14, 12)]⟩,
  ⟨14, 1, [(19, 11)]⟩,
  ⟨10, 2, []⟩,
  ⟨5, 2, []⟩,
  ⟨2, 2, []⟩,
  ⟨1, 2, [(7, 15), (9, 17), (11, 23)]⟩,
  ⟨8, 1, [(13, 16)]⟩,
  ⟨6, 2, []⟩,
  ⟨6, 2, [(14, 18), (16, 22)]⟩,
  ⟨15, 1, [(19, 19), (20, 21)]⟩,
  ⟨20, 1, [(25, 20)]⟩,
  ⟨16, 2, []⟩,
  ⟨11, 2, []⟩,
  ⟨10, 1, []⟩,
  ⟨5, 1, []⟩,
  ⟨2, 2, [(8, 25), (10, 28), (12, 34)]⟩,
  ⟨9, 1, [(13, 26), (14, 27)]⟩,
  ⟨3, 3, []⟩,
  ⟨7, 2, []⟩,
  ⟨3, 3, [(15, 29), (18, 33)]⟩,
  ⟨12, 2, [(20, 30), (22, 32)]⟩,
  ⟨1, 5, [(26, 31)]⟩,
  ⟨17, 2, []⟩,
  ⟨16, 1, []⟩,
  ⟨11, 1, []⟩,
  ⟨6, 1, []⟩,
  ⟨1, 2, [(7, 36), (9, 38), (11, 41)]⟩,
  ⟨8, 1, [(13, 37)]⟩,
  ⟨8, 2, []⟩,
  ⟨1, 3, [(13, 39), (16, 40)]⟩,
  ⟨8, 2, []⟩,
  ⟨10, 1, []⟩,
  ⟨1, 3, [(13, 42), (16, 43)]⟩,
  ⟨8, 2, []⟩,
  ⟨1, 4, [(21, 44)]⟩,
  ⟨2, 5, [(27, 45)]⟩,
  ⟨18, 2, []⟩
]

set_option maxRecDepth 12000 in
private theorem five_strict_6 : r 6 (5*6) < 5*6-5 :=
  strict_of_cover (by decide) cover6 (by decide)

private def cover10 : Array Pivot := #[
  ⟨1, 1, [(1, 1), (2, 3), (3, 7), (4, 13), (5, 21), (6, 32), (7, 45), (8, 61), (9, 79), (10, 98)]⟩,
  ⟨2, 1, [(11, 2)]⟩,
  ⟨2, 2, []⟩,
  ⟨3, 1, [(11, 4), (12, 6)]⟩,
  ⟨12, 1, [(21, 5)]⟩,
  ⟨4, 2, []⟩,
  ⟨1, 2, []⟩,
  ⟨4, 1, [(11, 8), (12, 9), (13, 12)]⟩,
  ⟨2, 2, []⟩,
  ⟨13, 1, [(21, 10), (22, 11)]⟩,
  ⟨1, 3, []⟩,
  ⟨5, 2, []⟩,
  ⟨2, 2, []⟩,
  ⟨5, 1, [(11, 14), (12, 16), (13, 17), (14, 20)]⟩,
  ⟨12, 1, [(21, 15)]⟩,
  ⟨6, 2, []⟩,
  ⟨1, 2, []⟩,
  ⟨6, 2, [(22, 18), (24, 19)]⟩,
  ⟨2, 3, []⟩,
  ⟨14, 1, []⟩,
  ⟨1, 2, []⟩,
  ⟨6, 1, [(11, 22), (12, 23), (13, 26), (14, 27), (15, 31)]⟩,
  ⟨2, 2, []⟩,
  ⟨13, 1, [(21, 24), (22, 25)]⟩,
  ⟨1, 3, []⟩,
  ⟨7, 2, []⟩,
  ⟨2, 2, []⟩,
  ⟨7, 2, [(21, 28), (23, 29), (25, 30)]⟩,
  ⟨1, 3, []⟩,
  ⟨1, 3, []⟩,
  ⟨15, 1, []⟩,
  ⟨2, 2, []⟩,
  ⟨1, 2, [(11, 33), (13, 35), (15, 39), (17, 43), (19, 44)]⟩,
  ⟨12, 1, [(21, 34)]⟩,
  ⟨8, 2, []⟩,
  ⟨14, 1, [(21, 36), (22, 37), (23, 38)]⟩,
  ⟨8, 2, []⟩,
  ⟨2, 3, []⟩,
  ⟨8, 2, []⟩,
  ⟨8, 2, [(22, 40), (24, 41), (26, 42)]⟩,
  ⟨2, 3, []⟩,
  ⟨1, 3, []⟩,
  ⟨16, 1, []⟩,
  ⟨7, 1, []⟩,
  ⟨7, 1, []⟩,
  ⟨2, 2, [(12, 46), (14, 49), (16, 55), (18, 59), (20, 60)]⟩,
  ⟨13, 1, [(21, 47), (22, 48)]⟩,
  ⟨2, 3, []⟩,
  ⟨9, 2, []⟩,
  ⟨15, 1, [(21, 50), (22, 52), (23, 53), (24, 54)]⟩,
  ⟨22, 1, [(31, 51)]⟩,
  ⟨16, 2, []⟩,
  ⟨9, 2, []⟩,
  ⟨3, 3, []⟩,
  ⟨9, 2, []⟩,
  ⟨2, 3, [(23, 56), (26, 57), (29, 58)]⟩,
  ⟨3, 3, []⟩,
  ⟨9, 2, []⟩,
  ⟨17, 1, []⟩,
  ⟨8, 1, []⟩,
  ⟨8, 1, []⟩,
  ⟨1, 2, [(11, 62), (13, 64), (15, 68), (17, 74), (19, 78)]⟩,
  ⟨12, 1, [(21, 63)]⟩,
  ⟨10, 2, []⟩,
  ⟨14, 1, [(21, 65), (22, 66), (23, 67)]⟩,
  ⟨10, 2, []⟩,
  ⟨3, 3, []⟩,
  ⟨10, 2, []⟩,
  ⟨1, 3, [(22, 69), (25, 72), (28, 73)]⟩,
  ⟨23, 1, [(31, 70), (32, 71)]⟩,
  ⟨11, 3, []⟩,
  ⟨17, 2, []⟩,
  ⟨10, 2, []⟩,
  ⟨16, 1, []⟩,
  ⟨1, 3, [(22, 75), (25, 76), (28, 77)]⟩,
  ⟨3, 3, []⟩,
  ⟨10, 2, []⟩,
  ⟨18, 1, []⟩,
  ⟨9, 1, []⟩,
  ⟨2, 2, [(12, 80), (14, 83), (16, 87), (18, 93), (20, 97)]⟩,
  ⟨13, 1, [(21, 81), (22, 82)]⟩,
  ⟨1, 3, []⟩,
  ⟨11, 2, []⟩,
  ⟨1, 3, [(22, 84), (25, 85), (28, 86)]⟩,
  ⟨11, 2, []⟩,
  ⟨15, 1, []⟩,
  ⟨15, 1, []⟩,
  ⟨2, 3, [(23, 88), (26, 91), (29, 92)]⟩,
  ⟨2, 4, [(34, 89), (38, 90)]⟩,
  ⟨24, 1, []⟩,
  ⟨24, 1, []⟩,
  ⟨11, 2, []⟩,
  ⟨17, 1, []⟩,
  ⟨1, 3, [(22, 94), (25, 95), (28, 96)]⟩,
  ⟨11, 2, []⟩,
  ⟨2, 3, []⟩,
  ⟨11, 2, []⟩,
  ⟨10, 1, []⟩,
  ⟨1, 2, [(11, 99), (13, 101), (15, 105), (17, 109), (19, 118)]⟩,
  ⟨12, 1, [(21, 100)]⟩,
  ⟨12, 2, []⟩,
  ⟨14, 1, [(21, 102), (22, 103), (23, 104)]⟩,
  ⟨12, 2, []⟩,
  ⟨2, 3, []⟩,
  ⟨12, 2, []⟩,
  ⟨2, 3, [(23, 106), (26, 107), (29, 108)]⟩,
  ⟨12, 2, []⟩,
  ⟨16, 1, []⟩,
  ⟨16, 1, []⟩,
  ⟨3, 3, [(21, 110), (24, 111), (27, 116), (30, 117)]⟩,
  ⟨12, 2, []⟩,
  ⟨3, 4, [(31, 112), (35, 114), (39, 115)]⟩,
  ⟨32, 1, [(41, 113)]⟩,
  ⟨26, 2, []⟩,
  ⟨25, 1, []⟩,
  ⟨25, 1, []⟩,
  ⟨12, 2, []⟩,
  ⟨18, 1, []⟩,
  ⟨2, 3, [(23, 119), (26, 120), (29, 121)]⟩,
  ⟨12, 2, []⟩,
  ⟨3, 3, []⟩,
  ⟨12, 2, []⟩
]

set_option maxRecDepth 12000 in
private theorem five_strict_10 : r 10 (5*10) < 5*10-5 :=
  strict_of_cover (by decide) cover10 (by decide)

end Erdos142.FixedRatio

namespace Erdos142.FixedRatio

open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- The exceptional length ten needs six deletions. -/
theorem ten_fifty : r 10 50 = 44 := by
  have hu := five_strict_10
  change r 10 50 < 45 at hu
  apply le_antisymm (by omega)
  let H : Finset ℕ := {6, 13, 20, 27, 34, 41}
  let S := Finset.Icc 1 50 \ H
  have hc : S.card = 44 := by decide
  rw [← hc]
  apply card_le_r (S := S) Finset.sdiff_subset
  apply (apFree_iff (by decide : 1 < 10)).2
  rintro ⟨a, d, hd, ht⟩
  have ha := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (ht 0 (by decide))).1
  have he := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (ht 9 (by decide))).1
  simp only [Nat.zero_mul,Nat.add_zero] at ha
  have cert : ∀ a : Fin 51, ∀ d : Fin 6, 0 < a.val → 0 < d.val →
      a.val+9*d.val ≤ 50 → ∃ i : Fin 10, a.val+i.val*d.val ∈ H := by decide
  obtain ⟨i, hi⟩ := cert ⟨a,by omega⟩ ⟨d,by omega⟩ ha.1 hd he.2
  exact (Finset.mem_sdiff.mp (ht i.val i.isLt)).2 hi

/-- Exactly the progression lengths attaining the five-disjoint-block bound. -/
theorem five_blocks_iff {k : ℕ} (hk : 2 ≤ k) :
    r k (5*k) = 5*k-5 ↔ 7 ≤ k ∧ k ≠ 10 := by
  constructor
  · intro he
    constructor
    · by_contra! hsmall
      interval_cases k <;> first
        | exact (ne_of_lt five_strict_2) he
        | exact (ne_of_lt five_strict_3) he
        | exact (ne_of_lt five_strict_4) he
        | exact (ne_of_lt five_strict_5) he
        | exact (ne_of_lt five_strict_6) he
    · rintro rfl
      exact (ne_of_lt five_strict_10) he
  · rintro ⟨h, hne⟩
    exact five_blocks_of_seven h hne

end Erdos142.FixedRatio
