import research.erdos1052.ChainJumpBounds

/-!
# Testing a proposed rational product by finite integer inequalities

The exact lower and upper bounds have the same limit. Testing the
chains at a common depth suffices to characterize their normalized product.
A genuine value also passes the tests at independently chosen depths.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

def chainProductWindow (I : Finset ℕ) (q e : ℕ → ℕ → ℕ) (u v : ℕ) (k : ℕ → ℕ) : Prop :=
  let S := ∏ i ∈ I, chainScale (e i) (k i)
  (∏ i ∈ I, (q i (k i)-1))*v ≤ u*S ∧ u*S < (∏ i ∈ I, q i (k i))*v

theorem chain_lower_tendsto_normalized {q e : ℕ → ℕ} (hq : ∀ n, 1 < q n)
    (he : ∀ n, 0 < e n) (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) :
    Tendsto (chainLower q e) atTop (𝓝 (normalizedChainLimit q e)) := by
  have inc : StrictMono (chainScale e) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have pos := chainScale_pos e n
    have pow : 1 < (2:ℕ)^(e n) := one_lt_pow₀ (by decide) (he n).ne'
    simpa only [chainScale,one_mul] using Nat.mul_lt_mul_of_pos_right pow pos
  have zero : Tendsto (fun n => (1:ℝ)/(chainScale e n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp inc.tendsto_atTop
  have conv := (normalized_chain_limit_spec hq he step).2.1.sub zero
  rw [sub_zero] at conv
  exact conv.congr fun n => (sub_div _ _ _).symm

private theorem window_iff_real {I : Finset ℕ} {q e : ℕ → ℕ → ℕ} {u v : ℕ}
    (hv : 0<v) (hq : ∀ i ∈ I, ∀ n, 1 < q i n) (k : ℕ → ℕ) :
    chainProductWindow I q e u v k ↔
      (∏ i ∈ I, chainLower (q i) (e i) (k i)) ≤ (u:ℝ)/v ∧
        (u:ℝ)/v < ∏ i ∈ I, chainUpper (q i) (e i) (k i) := by
  have Spos : 0 < ∏ i ∈ I, chainScale (e i) (k i) :=
    Finset.prod_pos fun i _ => chainScale_pos (e i) (k i)
  have ls : (∏ i ∈ I, ((q i (k i):ℝ)-1)) = ((∏ i ∈ I, (q i (k i)-1):ℕ):ℝ) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (hq i hi _).le,Nat.cast_one]
  simp only [chainProductWindow,chainLower,chainUpper,Finset.prod_div_distrib,
    ls,← Nat.cast_prod]
  have sv : (0:ℝ)<(∏ i ∈ I, chainScale (e i) (k i) : ℕ) := by exact_mod_cast Spos
  have vv : (0:ℝ)<v := by exact_mod_cast hv
  rw [div_le_div_iff₀ sv vv,div_lt_div_iff₀ vv sv]
  norm_cast

theorem normalized_chain_product_window (I : Finset ℕ) (nonempty : I.Nonempty)
    (q e : ℕ → ℕ → ℕ) (hq : ∀ i ∈ I, ∀ n, 1 < q i n)
    (he : ∀ i ∈ I, ∀ n, 0 < e i n)
    (step : ∀ i ∈ I, ∀ n, q i (n+1)+1 = 2^(e i n)*q i n) (u v : ℕ) (hv : 0<v)
    (ratio : (∏ i ∈ I, normalizedChainLimit (q i) (e i)) = (u:ℝ)/v) (k : ℕ → ℕ) :
    chainProductWindow I q e u v k := by
  apply (window_iff_real hv hq k).mpr
  rw [← ratio]
  have bounds (i : ℕ) (hi : i ∈ I) := normalized_chain_limit_spec (hq i hi) (he i hi) (step i hi)
  constructor
  · apply Finset.prod_le_prod _ (fun i hi => ((bounds i hi).2.2 (k i)).1)
    intro i hi
    have pos : (1:ℝ) ≤ q i (k i) := by exact_mod_cast (hq i hi _).le
    exact div_nonneg (sub_nonneg.mpr pos) (Nat.cast_nonneg _)
  · exact Finset.prod_lt_prod_of_nonempty (fun i hi => (bounds i hi).1)
      (fun i hi => ((bounds i hi).2.2 (k i)).2) nonempty

theorem normalized_chain_ratio_iff_integer_windows (I : Finset ℕ) (nonempty : I.Nonempty)
    (q e : ℕ → ℕ → ℕ) (hq : ∀ i ∈ I, ∀ n, 1 < q i n)
    (he : ∀ i ∈ I, ∀ n, 0 < e i n)
    (step : ∀ i ∈ I, ∀ n, q i (n+1)+1 = 2^(e i n)*q i n) (u v : ℕ) (hv : 0<v) :
    (∏ i ∈ I, normalizedChainLimit (q i) (e i)) = (u:ℝ)/v ↔
      ∀ n : ℕ, chainProductWindow I q e u v (fun _ => n) := by
  constructor
  · intro h n
    exact normalized_chain_product_window I nonempty q e hq he step u v hv h _
  · intro hw
    have lr (n : ℕ) := (window_iff_real hv hq _).mp (hw n)
    have lo := tendsto_finsetProd I (fun i hi => chain_lower_tendsto_normalized (hq i hi) (he i hi) (step i hi))
    have up := tendsto_finsetProd I (fun i hi => (normalized_chain_limit_spec (hq i hi) (he i hi) (step i hi)).2.1)
    exact le_antisymm (le_of_tendsto' lo fun n => (lr n).1) (ge_of_tendsto' up fun n => (lr n).2.le)

end Erdos1052.ForcedCore
