import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3

/-!
# Two anchor lines with a positive proportion of common transversals

Choose one other line at each marked point of a fixed line. Count ordered pairs
of distinct choices, then average over ordered pairs of anchor lines.

Credit: @manolosake
-/

open EuclideanGeometry
open scoped Classical Finset

namespace DualAnchorCounting

private abbrev Incident (a q : ℝ²) : Prop :=
  q 1 = a 0 * q 0 - a 1

private def Transverse (Q : Finset ℝ²) (b : ℝ²) (p : ℝ² × ℝ²) : Prop :=
  p.1 ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2 ∧
    ∃ q r : ℝ², q ∈ Q ∧ r ∈ Q ∧ q ≠ r ∧
      Incident p.1 q ∧ Incident b q ∧ Incident p.2 r ∧ Incident b r

/-- From each marked point of a fixed line choose a different incident line.
Distinct marked points have different choices, since two lines meet at most once. -/
private theorem anchor_pairs (A Q : Finset ℝ²) (b : ℝ²)
    (hfour : ∀ q ∈ Q, (A.filter (fun a => Incident a q)).card = 4) :
    (Q.filter (Incident b)).offDiag.card ≤
      ((A ×ˢ A).bipartiteAbove (Transverse Q) b).card := by
  classical
  let M := Q.filter (Incident b)
  have other (q : ℝ²) (hq : q ∈ M) :
      ∃ a : ℝ², a ∈ A ∧ a ≠ b ∧ Incident a q := by
    have hqQ := (Finset.mem_filter.mp hq).1
    have hcard : 1 < (A.filter (fun a => Incident a q)).card := by
      rw [hfour q hqQ]
      decide
    obtain ⟨a, ha, hne⟩ := Finset.exists_mem_ne hcard b
    exact ⟨a, (Finset.mem_filter.mp ha).1, hne, (Finset.mem_filter.mp ha).2⟩
  choose! f hf hne hi using other
  have inj {q r : ℝ²} (hq : q ∈ M) (hr : r ∈ M) (he : f q = f r) : q = r := by
    exact OMA.R_Erdos101_erdos_101_R6_H2_R3.dual_two_lines_inter_unique
      (hne q hq) (hi q hq) (Finset.mem_filter.mp hq).2
      (he ▸ hi r hr) (Finset.mem_filter.mp hr).2
  apply Finset.card_le_card_of_injOn (fun p : ℝ² × ℝ² => (f p.1, f p.2))
  · intro p hp
    obtain ⟨hq, hr, hqr⟩ := Finset.mem_offDiag.mp hp
    exact (Finset.mem_bipartiteAbove (Transverse Q)).mpr
      ⟨Finset.mem_product.mpr ⟨hf _ hq, hf _ hr⟩,
       fun h => hqr (inj hq hr h), (hne _ hq).symm, (hne _ hr).symm,
       p.1, p.2, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hr).1, hqr,
       hi _ hq, (Finset.mem_filter.mp hq).2, hi _ hr, (Finset.mem_filter.mp hr).2⟩
  · intro p hp t ht h
    obtain ⟨hp₁, hp₂, _⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨ht₁, ht₂, _⟩ := Finset.mem_offDiag.mp ht
    exact Prod.ext (inj hp₁ ht₁ (congrArg Prod.fst h)) (inj hp₂ ht₂ (congrArg Prod.snd h))

private theorem many_pairs {M : Finset ℝ²} {x : ℝ}
    (hx : 2 ≤ x) (hk : x ≤ M.card) :
    x ^ 2 / 2 ≤ (M.offDiag.card : ℝ) := by
  have hk₂ : (2 : ℝ) ≤ M.card := hx.trans hk
  rw [Finset.offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ M.card by exact_mod_cast (show (1 : ℝ) ≤ M.card by linarith))]
  have hs := mul_self_le_mul_self (by linarith : 0 ≤ x) hk
  nlinarith [mul_nonneg (Nat.cast_nonneg M.card) (sub_nonneg.mpr hk₂)]

end DualAnchorCounting

open DualAnchorCounting

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R3.H1 := by
  classical
  intro η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
  let c := η ^ 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, N, ?_⟩
  intro A Q hAN _ hfour hdegree
  have hn : 2 / η < (A.card : ℝ) := hN.trans_le (by exact_mod_cast hAN)
  have hpos : (0 : ℝ) < A.card := lt_trans (by positivity : 0 < 2 / η) hn
  have htwo : 2 ≤ η * (A.card : ℝ) := by
    simpa only [mul_comm] using ((div_lt_iff₀ hη).mp hn).le
  have hA : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  let R := Transverse Q
  have hrow (b : ℝ²) (hb : b ∈ A) :
      c * (A.card : ℝ) ^ 2 ≤ (((A ×ˢ A).bipartiteAbove R b).card : ℝ) := by
    calc
      c * (A.card : ℝ) ^ 2 = (η * (A.card : ℝ)) ^ 2 / 2 := by dsimp [c]; ring
      _ ≤ ((Q.filter (Incident b)).offDiag.card : ℝ) := many_pairs htwo (hdegree b hb)
      _ ≤ _ := by exact_mod_cast anchor_pairs A Q b hfour
  have hpair : ∃ p ∈ A ×ˢ A, c * (A.card : ℝ) ≤ ((A.bipartiteBelow R p).card : ℝ) := by
    by_contra! hall
    have h := Finset.card_nsmul_lt_card_nsmul_of_le_of_lt R (hA.product hA) hrow hall
    simp only [nsmul_eq_mul, Finset.card_product, Nat.cast_mul] at h
    nlinarith only [h]
  obtain ⟨⟨u,v⟩, huv, hB⟩ := hpair
  let B := A.bipartiteBelow R (u,v)
  have spec {b : ℝ²} (hb : b ∈ B) : Transverse Q b (u,v) :=
    ((Finset.mem_bipartiteBelow R).mp hb).2
  have hcard : (0 : ℝ) < B.card := (mul_pos hc hpos).trans_le hB
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < B.card by exact_mod_cast hcard)
  exact ⟨u, v, (Finset.mem_product.mp huv).1, (Finset.mem_product.mp huv).2, (spec hb).1,
    B, fun _ hx => ((Finset.mem_bipartiteBelow R).mp hx).1,
    fun hu => (spec hu).2.1 rfl, fun hv => (spec hv).2.2.1 rfl,
    hB, fun _ hx => (spec hx).2.2.2⟩
