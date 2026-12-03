import OMAStatements.S_mo_234106

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace EulerDeletion

open OMA.S_mo_234106

/-- Up to the cutoff, the surviving positive integers consist of one alone. -/
theorem partialSum_before_cutoff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (ε : ℝ) (N : ℕ) (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime)
    {x : ℝ} (hx : 1 < x) (hxN : x ≤ N) :
    partialSum χ ε (smallPrimes N ∪ A) x = 1 := by
  classical
  have hset : (Finset.Ico 1 ⌈x⌉₊).filter
      (fun n => ∀ p ∈ smallPrimes N ∪ A, ¬ p ∣ n) = {1} := by
    ext n
    constructor
    · intro hn
      obtain ⟨hni, hdiv⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hni
      simp only [Finset.mem_singleton]
      by_contra hne
      have hnN : n ≤ N := le_trans (Nat.le_of_lt hnlt) (Nat.ceil_le.mpr hxN)
      have hp : n.minFac ∈ smallPrimes N := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Nat.minFac_le hnpos
          omega), Nat.minFac_prime hne⟩
      exact hdiv _ (Finset.mem_union_left A hp) (Nat.minFac_dvd n)
    · intro hn
      obtain rfl := Finset.mem_singleton.mp hn
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_ceil.mpr (by simpa using hx)⟩, ?_⟩
      intro p hp hd
      have hprime : p.Prime := (Finset.mem_union.mp hp).elim
        (fun h => (Finset.mem_filter.mp h).2) (hA p)
      exact hprime.not_dvd_one hd
  unfold partialSum
  rw [hset]
  simp

/-- For a fixed t > 1 the weighted sums are eventually exactly one. -/
theorem partialSum_eventually_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (ε : ℝ) (A : ℕ → Finset ℕ) (hA : ∀ N p, p ∈ A N → p.Prime)
    {t : ℝ} (ht : 1 < t) :
    ∀ᶠ N : ℕ in atTop, partialSum χ ε (smallPrimes N ∪ A N) t = 1 := by
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with N hN
  exact partialSum_before_cutoff χ ε N (A N) (hA N) ht (Nat.ceil_le.mp hN)

/-- The cutoff step functions are measurable, including at integer endpoints. -/
theorem measurable_partialSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (ε : ℝ) (S : Finset ℕ) : Measurable (partialSum χ ε S) := by
  classical
  let f : ℕ → ℂ := fun m => ∑ n ∈ (Finset.Ico 1 m).filter (fun n => ∀ p ∈ S, ¬ p ∣ n),
    χ (n : ZMod q) / (((n : ℝ) ^ ε : ℝ) : ℂ)
  exact (measurable_of_countable (f := f)).comp Nat.measurable_ceil

/-- A single partial-sum bound makes the Abel transforms converge to one at
every z with Re(z)>2ε, for all choices of the extra deleted primes. -/
theorem abel_transforms_tend_to_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    {ε K : ℝ} (hε : 0 < ε) (A : ℕ → Finset ℕ) (hA : ∀ N p, p ∈ A N → p.Prime)
    (hK : ∀ N t, 1 ≤ t → ‖partialSum χ ε (smallPrimes N ∪ A N) t‖ ≤ K * t ^ ε)
    {z : ℂ} (hz : 2 * ε < z.re) :
    Tendsto (fun N => (z - (ε : ℂ)) * ∫ t : ℝ in Ioi (1 : ℝ),
      partialSum χ ε (smallPrimes N ∪ A N) t *
        (t : ℂ) ^ (-((z - (ε : ℂ)) + 1))) atTop (𝓝 1) := by
  let w := z - (ε : ℂ)
  have hw : ε < w.re := by change ε < z.re - ε; linarith
  have hwpos : 0 < w.re := hε.trans hw
  have hw0 : w ≠ 0 := by intro h; simp [h] at hwpos
  let g := fun t : ℝ => (t : ℂ) ^ (-(w + 1))
  have hpow : (-(w + 1)).re < -1 := by simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith
  have hgi : IntegrableOn g (Ioi (1 : ℝ)) := integrableOn_Ioi_cpow_of_lt hpow zero_lt_one
  have hD : Tendsto (fun N => ∫ t : ℝ in Ioi (1 : ℝ),
      partialSum χ ε (smallPrimes N ∪ A N) t * g t) atTop (𝓝 (∫ t : ℝ in Ioi (1 : ℝ), g t)) := by
    apply tendsto_integral_of_dominated_convergence (fun t : ℝ => K * t ^ (ε - w.re - 1))
    · intro N
      exact (measurable_partialSum χ ε _).aestronglyMeasurable.mul hgi.aestronglyMeasurable
    · exact (integrableOn_Ioi_rpow_of_lt (by linarith : ε - w.re - 1 < -1) zero_lt_one).const_mul K
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, show ‖g t‖ = t ^ (-(w.re + 1)) by
        simp [g, Complex.norm_cpow_eq_rpow_re_of_pos htpos]]
      calc
        _ ≤ (K * t ^ ε) * t ^ (-(w.re + 1)) :=
          mul_le_mul_of_nonneg_right (hK N t ht.le) (Real.rpow_nonneg htpos.le _)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      apply tendsto_const_nhds.congr'
      filter_upwards [partialSum_eventually_one χ ε A hA ht] with N hN
      simp [hN]
  have hi : w * (∫ t : ℝ in Ioi (1 : ℝ), g t) = 1 := by
    dsimp [g]
    rw [integral_Ioi_cpow_of_lt hpow zero_lt_one]
    simp [hw0, div_eq_mul_inv]
  simpa only [w, g, hi] using hD.const_mul w

/-- A zero shared by all Abel transforms excludes a uniform bound. -/
theorem no_bound_at_common_abel_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {ε : ℝ} (hε : 0 < ε) (A : ℕ → Finset ℕ) (hA : ∀ N p, p ∈ A N → p.Prime)
    {z : ℂ} (hz : 2 * ε < z.re)
    (hzero : ∀ N, (z - (ε : ℂ)) * (∫ t : ℝ in Ioi (1 : ℝ),
      partialSum χ ε (smallPrimes N ∪ A N) t *
        (t : ℂ) ^ (-((z - (ε : ℂ)) + 1))) = 0) :
    ¬ ∃ K : ℝ, ∀ N t, 1 ≤ t → ‖partialSum χ ε (smallPrimes N ∪ A N) t‖ ≤ K * t ^ ε := by
  rintro ⟨K, hK⟩
  have h := abel_transforms_tend_to_one χ hε A hA hK hz
  simp only [hzero] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

end EulerDeletion
