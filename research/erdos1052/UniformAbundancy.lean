import research.erdos1052.SupportRank
import Mathlib.NumberTheory.Chebyshev

/-!
# Uniform convergence of the large-prime abundancy tail

For each fixed core, the product over simple primes above a moving cutoff
tends uniformly to one, across every admissible completion and every exponent.
The counting input is Chebyshev's upper estimate on the number of primes.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

def largeSupport (S : Finset ℕ) (K : ℕ) : Finset ℕ := S.filter fun p => 2^K ≤ p

noncomputable def dyadicLoss (c K : ℕ) : ℝ :=
  (2*((2*c).primeFactorsList.length + (Nat.primeCounting (2^K):ℝ))+4)/(2:ℝ)^K

theorem completion_tail_counting_bound {a c K : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ho : ∀ q ∈ S, q ≠ 2) (hk : 4 < 2^K) :
    (∏ q ∈ largeSupport S K, abundance q)*(1-
      (2*((2*c).primeFactorsList.length+(Nat.primeCounting (2^K):ℚ))+4)/(2:ℚ)^K) ≤ 1 := by
  let D := S.filter fun q => q < 2^K
  let P := 2*c*supportProd D
  have hD : D ⊆ S := Finset.filter_subset _ _
  have he : S\D = largeSupport S K := by
    ext q
    by_cases hs : q ∈ S <;> simp [D, largeSupport, hs]
  have hP : 0<P := Nat.mul_pos (Nat.mul_pos (by decide) H.core_pos)
    (Finset.prod_pos fun q h => (H.primes q (hD h)).1.pos)
  have hs : (2^a+1)*(sigma c*shifts D)*shifts (S\D) = 2^a*P*supportProd (S\D) :=
    strip_forced_balance H hD (by dsimp [P]; ring)
  have hd : shifts (S\D) ∣ 2^a*P*supportProd (S\D) := hs ▸ dvd_mul_left _ _
  have tail := uniform_forest_tail hP
    (fun q h => ⟨(H.primes q (Finset.sdiff_subset h)).1,ho q (Finset.sdiff_subset h)⟩)
    hd hk (fun q h => by rw [he] at h; have hl := (Finset.mem_filter.mp h).2; omega)
  rw [he] at tail
  have hcount : D.card ≤ Nat.primeCounting (2^K) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hq).2.le,(H.primes q (hD hq)).1⟩
  have hp : 0 < supportProd D := Finset.prod_pos fun q h => (H.primes q (hD h)).1.pos
  have n2 : 2*c ≠ 0 := by have h := H.core_pos; positivity
  have hslots : P.primeFactorsList.length ≤ (2*c).primeFactorsList.length+Nat.primeCounting (2^K) := by
    dsimp [P]
    rw [(Nat.perm_primeFactorsList_mul n2 hp.ne').length_eq, List.length_append,
      support_factor_count (fun q h => (H.primes q (hD h)).1)]
    omega
  have hc' : (P.primeFactorsList.length:ℚ) ≤ (2*c).primeFactorsList.length+(Nat.primeCounting (2^K):ℚ) := by
    exact_mod_cast hslots
  apply le_trans _ tail
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun q _ => by unfold abundance; positivity)
  gcongr

theorem dyadic_prime_density :
    Tendsto (fun K : ℕ => (Nat.primeCounting (2^K):ℝ)/(2:ℝ)^K) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hlog := Real.tendsto_log_atTop.comp ht
  have hupper : Tendsto (fun K : ℕ => (Real.log 4+1)/Real.log ((2:ℝ)^K)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))] with K h
    have hf : ⌊(2:ℝ)^K⌋₊ = 2^K := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
      exact Nat.floor_natCast _
    rw [hf] at h
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^K)).mpr
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

theorem dyadicLoss_tendsto (c : ℕ) : Tendsto (dyadicLoss c) atTop (𝓝 0) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hf : Tendsto (fun K : ℕ => (2*((2*c).primeFactorsList.length:ℝ)+4)/(2:ℝ)^K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hg := hf.add (dyadic_prime_density.const_mul 2)
  simp only [mul_zero, add_zero] at hg
  apply hg.congr
  intro K
  unfold dyadicLoss
  ring

/-- For every fixed core and error tolerance, a single dyadic cutoff works
simultaneously for all exponents and all balanced simple supports. -/
theorem uniform_abundancy_tail (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ {a : ℕ} {S : Finset ℕ}, Completion a c S →
      (∀ q ∈ S, q ≠ 2) → ((∏ q ∈ largeSupport S K, abundance q : ℚ):ℝ) ≤ 1+ε := by
  have he : 0 < 1+ε := by linarith
  have bound := (tendsto_order.mp (dyadicLoss_tendsto c)).2 (ε/(1+ε)) (div_pos hε he)
  filter_upwards [bound, eventually_ge_atTop 3] with K hδ hK
  intro a S H ho
  have hk : 4 < 2^K := (by decide : 4 < 2^3).trans_le (Nat.pow_le_pow_right (by decide) hK)
  have hq := completion_tail_counting_bound H ho hk
  have hr : ((∏ q ∈ largeSupport S K, abundance q : ℚ):ℝ)*(1-dyadicLoss c K) ≤ 1 := by
    unfold dyadicLoss
    have lifted := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at lifted ⊢
    exact lifted
  have hδ' := (lt_div_iff₀ he).mp hδ
  have hp : 0 < 1-dyadicLoss c K := by
    have hsmall : ε/(1+ε)<1 := (div_lt_iff₀ he).mpr (by linarith)
    linarith
  apply (le_of_mul_le_mul_right · hp)
  exact hr.trans (by nlinarith)

theorem one_le_large_abundancy {a c : ℕ} {S : Finset ℕ} (H : Completion a c S) (K : ℕ) :
    1 ≤ ∏ q ∈ largeSupport S K, abundance q := by
  apply Finset.one_le_prod
  intro q hq
  have hp : (0:ℚ) < q := by exact_mod_cast (H.primes q (Finset.mem_filter.mp hq).1).1.pos
  apply (le_div_iff₀ hp).mpr
  linarith

theorem uniform_abundancy_distance (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ {a : ℕ} {S : Finset ℕ}, Completion a c S →
      (∀ q ∈ S, q ≠ 2) → |((∏ q ∈ largeSupport S K, abundance q : ℚ):ℝ)-1| < ε := by
  filter_upwards [uniform_abundancy_tail c (half_pos hε)] with K upper
  intro a S H ho
  have ht := upper H ho
  have hlo : (1:ℝ) ≤ ((∏ q ∈ largeSupport S K, abundance q : ℚ):ℝ) := by
    exact_mod_cast one_le_large_abundancy H K
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end Erdos1052.ForcedCore
