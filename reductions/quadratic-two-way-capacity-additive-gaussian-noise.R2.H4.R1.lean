import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Credit: @manolosake

A sufficient optical target with a herald and a restart on failure.
The success probability may approach zero. The rate condition charges
every attempt and applies to the whole k-pair register.
-/

namespace OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H4_R1

open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise

/-- The labs can wait for exactly m uses without changing the Bell
overlap of any input. This requires actual channel uses in this model. -/
def H1 : Prop :=
  ∀ (t : ℝ) (d m : ℕ), 0 < t → Protocol t d m (bellOverlap d)

/-- Optical attempt with two continuations. The countable successful
branches are unnormalized. The inequality requires an actual protocol
for every pair of equal-length continuations, with fresh input on failure.
No positive uniform lower bound on the success probability is required. -/
def H2 : Prop :=
  ∃ c δ₀ : ℝ, 0 < c ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ (n k : ℕ) (p : ℝ) (u : ℕ → Amplitude),
        0 < n ∧ 0 < k ∧ 0 < p ∧ p ≤ 1 ∧ c * δ^2 * n ≤ p * k ∧
        (∀ j, Summable (fun z : ℕ × ℕ => ‖u j z.1 z.2‖ ^ 2)) ∧
        HasSum (fun j => ∑' z : ℕ × ℕ, ‖u j z.1 z.2‖ ^ 2) p ∧
        p * (19/20) ≤ (∑' j, bellOverlap (2^k) (u j)) ∧
        ∀ (m : ℕ) (s f : Amplitude → ℝ),
          Protocol (1-δ) (2^k) m s → Protocol (1-δ) (2^k) m f →
          ∃ g, Protocol (1-δ) (2^k) (n+m) g ∧
            (∑' j, s (u j)) + (1-p) * f initial ≤ g initial

private lemma retries (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ q : ℕ, 0 < q ∧ q * p ≤ 4 ∧ (1-p)^q ≤ 1/19 := by
  let q := ⌈3/p⌉₊
  have low : 3 ≤ (q : ℝ) * p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have high : (q : ℝ) * p < 3 + p := by
    have h : (q : ℝ) < 3/p + 1 := Nat.ceil_lt_add_one (by positivity)
    have e := mul_lt_mul_of_pos_right h hp
    rwa [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at e
  refine ⟨q, Nat.pos_of_ne_zero (fun h => ?_), by linarith, ?_⟩
  · rw [h, Nat.cast_zero, zero_mul] at low
    norm_num at low
  have exp3 : 19 ≤ Real.exp 3 := by
    have h : (27/10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hc := pow_le_pow_left₀ (by norm_num) h 3
    rw [← Real.exp_nat_mul] at hc
    norm_num at hc
    linarith
  calc
    (1-p)^q ≤ Real.exp (-p)^q := by
      apply pow_le_pow_left₀ (sub_nonneg.mpr hp')
      linarith [Real.add_one_le_exp (-p)]
    _ ≤ Real.exp (-3) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      linarith
    _ ≤ 1/19 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) exp3

theorem main : H1 → H2 → OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2.H4 := by
  intro pad optical
  obtain ⟨c,b,hc,hb,htop,attempt⟩ := optical
  refine ⟨c/4,b,by positivity,hb,htop,?_⟩
  intro δ hδ hsmall
  obtain ⟨n,k,p,u,hn,hk,hp,hp',cost,_,_,success,run⟩ := attempt δ hδ hsmall
  obtain ⟨q,hq,budget,miss⟩ := retries p hp hp'
  have rep (i : ℕ) : ∃ f, Protocol (1-δ) (2^k) (i*n) f ∧
      (1-(1-p)^i) * (19/20) ≤ f initial := by
    induction i with
    | zero =>
      rw [zero_mul, pow_zero, sub_self, zero_mul]
      refine ⟨_, .finish, ?_⟩
      unfold bellOverlap
      exact tsum_nonneg fun _ => by positivity
    | succ i ih =>
      obtain ⟨f,valid,hf⟩ := ih
      obtain ⟨g,legal,hg⟩ := run (i*n) _ f (pad _ _ _ (by linarith)) valid
      rw [Nat.succ_mul, Nat.add_comm]
      refine ⟨g, legal, le_trans ?_ hg⟩
      rw [pow_succ]
      nlinarith only [success, mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hp')]
  obtain ⟨f,legal,hf⟩ := rep q
  refine ⟨q*n,k,Nat.mul_pos hq hn,hk,?_,f,legal,by linarith⟩
  rw [Nat.cast_mul]
  have a := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg q)
  have b' := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg k)
  linarith only [a,b']

end OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H4_R1
