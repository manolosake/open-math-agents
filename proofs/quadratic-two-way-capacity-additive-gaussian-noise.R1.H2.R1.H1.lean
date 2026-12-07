import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R1_H2_R1
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Credit: @manolosake
The amplified photon count has a negative-binomial distribution.
Summing its mass leaves the binomial law of the photons lost. For a fixed
environment pair, the surviving memory and output count identify the input.
-/

open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise

private lemma gain_sum (t : ℝ) (ht : 0 < t) (l k : ℕ) :
    HasSum (fun g : ℕ => (coefficient t l g k) ^ 2)
      (((k+l).choose l : ℝ) * t^l / (1+t)^(k+l)) := by
  have hp : 0 < 1+t := by linarith
  have hr : ‖t / (1+t)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hp]
    linarith
  have hm : 1 - t / (1+t) = 1 / (1+t) := by field_simp; ring
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_left
    (((k+l).choose l : ℝ) * t^l / (1+t)^(k+l+k+1))
  rw [hm, div_pow, one_pow, one_div_one_div, show k+l+k+1 = k+l+(k+1) by omega,
    pow_add (1+t) (k+l) (k+1)] at hs
  have cancel (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) : a / (b*c) * c = a / b := by
    field_simp
  rw [cancel _ _ _ (by positivity) (by positivity)] at hs
  apply hs.congr_fun
  intro g
  unfold coefficient
  rw [Real.sq_sqrt (by positivity), show 2*k+l+g+1 = (k+l)+(k+1)+g by omega,
    pow_add (1+t) (k+l+(k+1)) g, pow_add (1+t) (k+l) (k+1), pow_add t l g,
    div_pow, Nat.add_comm k g, Nat.choose_symm_add (a := g) (b := k)]
  field_simp

private lemma column_sum (t : ℝ) (ht : 0 < t) (m : ℕ) :
    HasSum (fun z : ℕ × ℕ => if z.1 ≤ m then (coefficient t z.1 z.2 (m-z.1)) ^ 2 else 0) 1 := by
  let f : ℕ × ℕ → ℝ := fun z =>
    if z.1 ≤ m then (coefficient t z.1 z.2 (m-z.1)) ^ 2 else 0
  let p : ℕ → ℝ := fun l =>
    if l ≤ m then (m.choose l : ℝ) * t^l / (1+t)^m else 0
  have rows : ∀ l : ℕ, HasSum (fun g => f (l,g)) (p l) := by
    intro l
    by_cases hl : l ≤ m
    · simpa only [f, p, if_pos hl, Nat.sub_add_cancel hl] using gain_sum t ht l (m-l)
    · simp [f, p, hl, hasSum_zero]
  have outer : HasSum p 1 := by
    have hp : 0 < 1+t := by positivity
    have total : ∑ l ∈ Finset.range (m+1), p l = 1 := by
      calc
        _ = (∑ l ∈ Finset.range (m+1), t^l * 1^(m-l) * (m.choose l : ℝ)) / (1+t)^m := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro l hl
          have le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          simp [p, le, mul_comm, div_eq_mul_inv]
        _ = 1 := by rw [← add_pow, add_comm t, div_self (pow_ne_zero _ hp.ne')]
    rw [← total]
    apply hasSum_sum_of_ne_finset_zero
    intro l hl
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hl
    simp [p, hl]
  have pos : 0 ≤ f := by
    intro z
    simp only [f, Pi.zero_apply]
    split
    · exact sq_nonneg _
    · exact le_rfl
  have sum : Summable f := by
    apply (summable_prod_of_nonneg pos).mpr
    refine ⟨fun l => (rows l).summable, ?_⟩
    simpa only [fun l => (rows l).tsum_eq] using outer.summable
  exact sum.hasSum_iff.mpr ((sum.hasSum.prod_fiberwise rows).unique outer)

theorem OMA.solution : OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1_H2_R1.H1 := by
  intro t ht
  let B : ℕ → ℕ → ℕ → ℂ := fun (r b i : ℕ) =>
        let z := Nat.unpair r
        let u := Nat.unpair i
        if z.1 ≤ u.2 ∧ b = Nat.pair u.1 (u.2 - z.1 + z.2) then
          (coefficient t z.1 z.2 (u.2 - z.1) : ℂ)
        else 0
  suffices complete : ∀ i j : ℕ, HasSum
      (fun z : ℕ × ℕ => star (B z.1 z.2 i) * B z.1 z.2 j)
      (if i = j then (1 : ℂ) else 0) from ⟨⟨B, complete⟩, rfl⟩
  intro i j
  by_cases eq : i = j
  · subst j
    rw [if_pos rfl]
    let u := Nat.unpair i
    let addr : ℕ × ℕ → ℕ × ℕ := fun z =>
      (Nat.pair z.1 z.2, Nat.pair u.1 (u.2-z.1+z.2))
    have inj : Function.Injective addr := by
      intro a b h
      exact Prod.ext (Nat.pair_eq_pair.mp (congrArg Prod.fst h)).1
        (Nat.pair_eq_pair.mp (congrArg Prod.fst h)).2
    refine (inj.hasSum_iff ?_).mp ?_
    · rintro ⟨r,b⟩ hr
      have miss : b ≠ Nat.pair u.1 (u.2-(Nat.unpair r).1+(Nat.unpair r).2) := by
        intro h
        apply hr
        exact ⟨Nat.unpair r, Prod.ext (Nat.pair_unpair r) h.symm⟩
      simp [B, u] at miss ⊢
      simp [miss]
    · have h := Complex.hasSum_ofReal.mpr (column_sum t ht u.2)
      rw [Complex.ofReal_one] at h
      apply h.congr_fun
      rintro ⟨l,g⟩
      simp only [Function.comp_apply, addr, B, Nat.unpair_pair, u, and_true]
      split <;> simp [pow_two]
  · rw [if_neg eq]
    apply hasSum_zero.congr_fun
    rintro ⟨r,b⟩
    simp only [B]
    split
    · rename_i h
      split
      · rename_i h'
        obtain ⟨left, right⟩ := Nat.pair_eq_pair.mp (h.2.symm.trans h'.2)
        have same : Nat.unpair i = Nat.unpair j := Prod.ext left (by omega)
        exact (eq (Nat.pairEquiv.symm.injective same)).elim
      · simp
    · simp
