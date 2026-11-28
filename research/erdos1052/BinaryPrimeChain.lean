import research.erdos1052.ChainRemainder
import research.erdos1052.CompactAbundancy
import Mathlib.NumberTheory.Real.Irrational

/-!
# A binary prime chain cannot have a rational abundancy limit

Write q(n+1)+1=2^e(n) q(n), with positive exponents and all q(n) odd
primes. The upper and lower approximants q(n)/s(n) and (q(n)-1)/s(n)
use the accumulated power of two s(n). A rational limit u/v would leave
bounded, positive integer remainders vq(n)-us(n), which the prime-chain
recurrence rules out.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

def chainScale (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 2^(e n)*chainScale e n

theorem chainScale_pos (e : ℕ → ℕ) (n : ℕ) : 0 < chainScale e n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by positivity) ih

noncomputable def chainUpper (q e : ℕ → ℕ) (n : ℕ) : ℝ := (q n:ℝ)/(chainScale e n:ℝ)

noncomputable def chainLower (q e : ℕ → ℕ) (n : ℕ) : ℝ := ((q n:ℝ)-1)/(chainScale e n:ℝ)

private theorem chain_factor_two {e : ℕ → ℕ} (he : ∀ n, 0 < e n) (n : ℕ) : 2 ≤ 2^(e n) := by
  simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ e n from he n)

theorem chain_strictMono {q e : ℕ → ℕ} (pr : ∀ n, (q n).Prime) (he : ∀ n, 0 < e n)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) : StrictMono q := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hf := Nat.mul_le_mul_right (q n) (chain_factor_two he n)
  have hp := (pr n).two_le
  have h := step n
  omega

theorem chain_intervals {q e : ℕ → ℕ} (he : ∀ n, 0 < e n)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) :
    StrictAnti (chainUpper q e) ∧ Monotone (chainLower q e) := by
  have sc (n : ℕ) : (chainScale e (n+1):ℝ) = (2:ℝ)^(e n)*(chainScale e n:ℝ) := by
    simp [chainScale]
  have st (n : ℕ) : (q (n+1):ℝ)+1 = (2:ℝ)^(e n)*(q n:ℝ) := by exact_mod_cast step n
  have pos (n : ℕ) : (0:ℝ) < chainScale e n := by exact_mod_cast chainScale_pos e n
  constructor
  · apply strictAnti_nat_of_succ_lt
    intro n
    apply (div_lt_div_iff₀ (pos (n+1)) (pos n)).mpr
    rw [sc]
    calc
      (q (n+1):ℝ)*(chainScale e n:ℝ) < ((2:ℝ)^(e n)*(q n:ℝ))*(chainScale e n:ℝ) :=
        mul_lt_mul_of_pos_right (by linarith [st n]) (pos n)
      _ = _ := by ring
  · apply monotone_nat_of_le_succ
    intro n
    apply (div_le_div_iff₀ (pos n) (pos (n+1))).mpr
    rw [sc]
    have hf : (2:ℝ) ≤ 2^(e n) := by exact_mod_cast chain_factor_two he n
    calc
      _ = (((q n:ℝ)-1)*(2:ℝ)^(e n))*(chainScale e n:ℝ) := by ring
      _ ≤ ((q (n+1):ℝ)-1)*(chainScale e n:ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hf,st n]) (pos n).le

theorem chain_lower_le_upper (q e : ℕ → ℕ) (n : ℕ) :
    chainLower q e n ≤ chainUpper q e n :=
  div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem chain_no_rational_normalized_limit {q e : ℕ → ℕ}
    (pr : ∀ n, (q n).Prime) (ho : ∀ n, q n ≠ 2) (he : ∀ n, 0 < e n)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) (u v : ℕ) (hv : 0<v) :
    ¬Tendsto (chainUpper q e) atTop (𝓝 ((u:ℝ)/v)) := by
  intro hlim
  obtain ⟨ha,hm⟩ := chain_intervals he step
  have upper (n : ℕ) : (u:ℝ)/v < chainUpper q e n :=
    (ha.antitone.le_of_tendsto hlim (n+1)).trans_lt (ha (Nat.lt_succ_self n))
  have lower (n : ℕ) : chainLower q e n ≤ (u:ℝ)/v :=
    ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun m h =>
      (hm h).trans (chain_lower_le_upper q e m))
  have vpos : (0:ℝ) < v := by exact_mod_cast hv
  have spos (n : ℕ) : (0:ℝ) < chainScale e n := by exact_mod_cast chainScale_pos e n
  have hgap (n : ℕ) : u*chainScale e n < v*q n := by
    have h := (div_lt_div_iff₀ vpos (spos n)).mp (upper n)
    rw [mul_comm (q n:ℝ)] at h
    exact_mod_cast h
  have hcap (n : ℕ) : v*q n ≤ u*chainScale e n+v := by
    have h := (div_le_div_iff₀ (spos n) vpos).mp (lower n)
    have h' : (v:ℝ)*(q n:ℝ) ≤ (u:ℝ)*(chainScale e n:ℝ)+v := by nlinarith only [h]
    exact_mod_cast h'
  let d (n : ℕ) := v*q n-u*chainScale e n
  have balance (n : ℕ) : d n + u*chainScale e n = v*q n := Nat.sub_add_cancel (hgap n).le
  have inc := chain_strictMono pr he step
  apply prime_chain_no_bounded_remainders pr ho inc step (d := d) (v := v)
  · exact fun n => Nat.sub_pos_of_lt (hgap n)
  · intro n
    have := balance n
    have := hcap n
    omega
  · intro n
    have h0 := congrArg (fun z => 2^(e n)*z) (balance n)
    have h1 := balance (n+1)
    have h2 := congrArg (fun z => v*z) (step n)
    simp only [chainScale] at h1
    nlinarith only [h0,h1,h2]

noncomputable def chainProduct (q : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (n+1), ((q k:ℝ)+1)/(q k:ℝ)

theorem chain_product_normalized {q e : ℕ → ℕ} (hp : ∀ n, 0 < q n)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) (n : ℕ) :
    chainProduct q n * chainUpper q e n = (q 0:ℝ)+1 := by
  have hq (k : ℕ) : (q k:ℝ) ≠ 0 := by exact_mod_cast (hp k).ne'
  have hs (k : ℕ) : (chainScale e k:ℝ) ≠ 0 := by exact_mod_cast (chainScale_pos e k).ne'
  induction n with
  | zero => simp [chainProduct,chainUpper,chainScale,hq]
  | succ n ih =>
    have hstep : ((q (n+1):ℝ)+1) = (2:ℝ)^(e n)*(q n:ℝ) := by exact_mod_cast step n
    have localStep : (((q (n+1):ℝ)+1)/(q (n+1):ℝ))*chainUpper q e (n+1) = chainUpper q e n := by
      unfold chainUpper
      rw [chainScale]
      push_cast
      field_simp [hq,hs]
      nlinarith only [hstep]
    change ((∏ k ∈ Finset.range (n+1+1), ((q k:ℝ)+1)/(q k:ℝ)) * _) = _
    rw [Finset.prod_range_succ, mul_assoc, localStep]
    exact ih

theorem chain_no_rational_product {q e : ℕ → ℕ} (pr : ∀ n, (q n).Prime)
    (ho : ∀ n, q n ≠ 2) (he : ∀ n, 0 < e n) (step : ∀ n, q (n+1)+1 = 2^(e n)*q n)
    (u v : ℕ) (hu : 0<u) (hv : 0<v) : ¬Tendsto (chainProduct q) atTop (𝓝 ((u:ℝ)/v)) := by
  intro h
  have pos (n : ℕ) : (0:ℝ)<q n := by exact_mod_cast (pr n).pos
  have prodpos (n : ℕ) : 0 < chainProduct q n := Finset.prod_pos fun k _ =>
    div_pos (by linarith [pos k]) (pos k)
  have val (n : ℕ) : ((q 0:ℝ)+1)/chainProduct q n = chainUpper q e n := by
    apply (div_eq_iff (prodpos n).ne').mpr
    rw [mul_comm]
    exact (chain_product_normalized (fun i => (pr i).pos) step n).symm
  have hconst : Tendsto (fun _ : ℕ => (q 0:ℝ)+1) atTop (𝓝 ((q 0:ℝ)+1)) := tendsto_const_nhds
  have huv : (u:ℝ) / v ≠ 0 := div_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')
  have hh := (hconst.div h huv).congr val
  have eq : ((q 0:ℝ)+1)/((u:ℝ)/v) = (((q 0+1)*v:ℕ):ℝ)/(u:ℝ) := by
    push_cast
    rw [div_div_eq_mul_div]
  rw [eq] at hh
  exact chain_no_rational_normalized_limit pr ho he step ((q 0+1)*v) u hu hh

theorem chain_product_irrational_limit {q e : ℕ → ℕ} (pr : ∀ n, (q n).Prime)
    (ho : ∀ n, q n ≠ 2) (he : ∀ n, 0 < e n) (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) :
    ∃ x : ℝ, Irrational x ∧ Tendsto (chainProduct q) atTop (𝓝 x) := by
  obtain ⟨ha,hm⟩ := chain_intervals he step
  let X := ⨅ n, chainUpper q e n
  have low (n : ℕ) : chainLower q e 0 ≤ chainUpper q e n :=
    (hm (Nat.zero_le n)).trans (chain_lower_le_upper q e n)
  have hlim : Tendsto (chainUpper q e) atTop (𝓝 X) :=
    tendsto_atTop_ciInf ha.antitone ⟨chainLower q e 0,fun _ ⟨n,hn⟩ => hn ▸ low n⟩
  have h0 : 0 < chainLower q e 0 := by
    have hp : (1:ℝ) < q 0 := by exact_mod_cast (pr 0).one_lt
    simpa [chainLower,chainScale] using (sub_pos.mpr hp)
  have hX : 0 < X := h0.trans_le (ge_of_tendsto' hlim low)
  let C := ((q 0:ℝ)+1)/X
  have hC : 0 < C := div_pos (by positivity) hX
  have hc : Tendsto (fun _ : ℕ => (q 0:ℝ)+1) atTop (𝓝 ((q 0:ℝ)+1)) := tendsto_const_nhds
  have hprod : Tendsto (chainProduct q) atTop (𝓝 C) := by
    apply (hc.div hlim hX.ne').congr
    intro n
    have pos : 0 < chainUpper q e n := h0.trans_le (low n)
    exact (div_eq_iff pos.ne').mpr (chain_product_normalized (fun i => (pr i).pos) step n).symm
  refine ⟨C,?_,hprod⟩
  rintro ⟨r,hr⟩
  have hrpos : 0 < r := (Rat.cast_pos (K := ℝ)).mp (hr ▸ hC)
  have hn := Rat.num_pos.mpr hrpos
  have heq : (r:ℝ) = (r.num.natAbs:ℝ)/(r.den:ℝ) := by
    have hn' := Int.natAbs_of_nonneg hn.le
    rw [Rat.cast_def]
    congr 1
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hn'.symm
  have hu : 0 < r.num.natAbs := Int.natAbs_pos.mpr hn.ne'
  apply chain_no_rational_product pr ho he step r.num.natAbs r.den hu r.den_pos
  simpa only [← heq,hr] using hprod

end Erdos1052.ForcedCore
