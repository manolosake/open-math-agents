import research.erdos1052.SupportLimit

/-!
# Exact limiting Euler product for a fixed core

Along a stable sequence of completions with exponents tending to infinity,
the products over dyadic prefixes of the limiting support converge to
2c/σ*(c). Every finite subset has strictly smaller product, so the limiting
support is infinite.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

noncomputable def realAbundancy (D : Finset ℕ) : ℝ := ((∏ q ∈ D, abundance q : ℚ) : ℝ)

noncomputable def coreLimit (c : ℕ) : ℝ := 2*(c:ℝ)/(sigma c:ℝ)

private theorem sigma_pos (c : ℕ) : 0 < sigma c :=
  Finset.prod_pos fun q hq => by omega

theorem realAbundancy_nonneg (D : Finset ℕ) : 0 ≤ realAbundancy D := by
  unfold realAbundancy
  exact_mod_cast Finset.prod_nonneg (s := D) (f := abundance) (fun q _ => by unfold abundance; positivity)

theorem realAbundancy_eq_ratio {D : Finset ℕ} (pos : ∀ q ∈ D, 0 < q) :
    realAbundancy D = (shifts D : ℝ) / (supportProd D : ℝ) := by
  have hp : 0 < supportProd D := Finset.prod_pos pos
  apply (eq_div_iff (by exact_mod_cast hp.ne' : (supportProd D : ℝ) ≠ 0)).mpr
  have hr := congrArg (fun x : ℚ => (x:ℝ)) (abundance_times_support pos)
  simpa only [realAbundancy,Rat.cast_mul,Rat.cast_natCast] using hr

theorem completion_abundancy {a c : ℕ} {S : Finset ℕ} (H : Completion a c S) :
    realAbundancy S = coreLimit c * (1 - 1/((2:ℝ)^a+1)) := by
  have pos (q : ℕ) (hq : q ∈ S) := (H.primes q hq).1.pos
  have hsp : 0 < supportProd S := Finset.prod_pos pos
  have hn : (supportProd S : ℝ) ≠ 0 := by exact_mod_cast hsp.ne'
  have hs : (sigma c : ℝ) ≠ 0 := by exact_mod_cast (sigma_pos c).ne'
  have hx : (2:ℝ)^a+1 ≠ 0 := by positivity
  have hb : ((2:ℝ)^a+1)*(sigma c:ℝ)*(shifts S:ℝ) =
      2*((2:ℝ)^a*(c:ℝ))*(supportProd S:ℝ) := by exact_mod_cast H.balance
  rw [realAbundancy_eq_ratio pos, coreLimit]
  field_simp [hn,hs,hx]
  nlinarith only [hb]

theorem completion_abundancy_tendsto {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => realAbundancy (S n)) atTop (𝓝 (coreLimit c)) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp ha
  have hd : Tendsto (fun n => (2:ℝ)^(a n)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change (2:ℝ)^(a n) ≤ _; linarith) ht
  have hr : Tendsto (fun n => (1:ℝ)/((2:ℝ)^(a n)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hone : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hone.sub hr).const_mul (coreLimit c)
  simp only [sub_zero,mul_one] at h
  exact h.congr fun n => (completion_abundancy (H n)).symm

theorem split_realAbundancy (S : Finset ℕ) (K : ℕ) :
    realAbundancy (S.filter (· < 2^K)) * realAbundancy (largeSupport S K) = realAbundancy S := by
  unfold realAbundancy largeSupport
  rw [← Rat.cast_mul]
  exact congrArg (fun x : ℚ => (x:ℝ)) (by
    simpa only [not_lt] using Finset.prod_filter_mul_prod_filter_not S (· < 2^K) abundance)

theorem strict_abundancy_of_ratio {c : ℕ} {D : Finset ℕ}
    (pos : ∀ p ∈ D, 0 < p) (hn' : sigma c*shifts D < 2*c*supportProd D) :
    realAbundancy D < coreLimit c := by
  have hp : 0 < supportProd D := Finset.prod_pos pos
  rw [realAbundancy_eq_ratio pos, coreLimit]
  apply (div_lt_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast sigma_pos c)).mpr
  rw [Nat.mul_comm (sigma c)] at hn'
  exact_mod_cast hn'
theorem stable_strict_abundancy {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (h : SupportStabilizes S L)
    {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ L) : realAbundancy D < coreLimit c := by
  obtain ⟨n, hn⟩ := (stable_finite_subset h hD).exists
  have pos (q : ℕ) (hq : q ∈ D) := ((H n).primes q (hn hq)).1.pos
  exact strict_abundancy_of_ratio pos (strict_ratio (H n) hn)

theorem stable_prefix_product_tendsto {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ho : ∀ n q, q ∈ S n → q ≠ 2)
    (ha : Tendsto a atTop atTop) (h : SupportStabilizes S L) :
    Tendsto (fun K => realAbundancy (supportPrefix L K)) atTop (𝓝 (coreLimit c)) := by
  classical
  have hc : 0 < coreLimit c := by
    unfold coreLimit
    have hp := (H 0).core_pos
    have hs := sigma_pos c
    positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (coreLimit c+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hεδ : δ*(coreLimit c+1)=ε := div_mul_cancel₀ _ (by linarith)
  filter_upwards [uniform_abundancy_tail c hδ] with K hur
  have hsub : (supportPrefix L K : Set ℕ) ⊆ L := fun q hq => (Finset.mem_filter.mp hq).2
  have hlo := stable_strict_abundancy H h hsub
  have hhi : coreLimit c ≤ realAbundancy (supportPrefix L K)*(1+δ) := by
    apply le_of_tendsto (completion_abundancy_tendsto H ha)
    filter_upwards [stable_prefix h K] with n hn
    rw [← split_realAbundancy (S n) K, hn]
    exact mul_le_mul_of_nonneg_left (hur (H n) (ho n)) (realAbundancy_nonneg _)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo.le)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo.le) hδ.le]

theorem finite_prefix_eventually_eq {L : Set ℕ} (hf : L.Finite) :
    ∀ᶠ K : ℕ in atTop, supportPrefix L K = hf.toFinset := by
  classical
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)
  filter_upwards [ht.eventually (eventually_gt_atTop (hf.toFinset.sup id))] with K hK
  ext q
  constructor
  · intro hq
    exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hq).2
  · intro hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.le_sup (f := id) hq).trans_lt hK),
      hf.mem_toFinset.mp hq⟩

theorem stable_limit_infinite {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ho : ∀ n q, q ∈ S n → q ≠ 2)
    (ha : Tendsto a atTop atTop) (h : SupportStabilizes S L) : L.Infinite := by
  intro hf
  have hconv := stable_prefix_product_tendsto H ho ha h
  have he : (fun K => realAbundancy (supportPrefix L K)) =ᶠ[atTop]
      (fun _ => realAbundancy hf.toFinset) := (finite_prefix_eventually_eq hf).mono fun _ e =>
    congrArg realAbundancy e
  have eq := tendsto_nhds_unique (hconv.congr' he) tendsto_const_nhds
  have lt := stable_strict_abundancy H h (D := hf.toFinset) (fun _ hp => hf.mem_toFinset.mp hp)
  exact lt.ne eq.symm

end Erdos1052.ForcedCore
