import research.erdos1052.FermatSeed

/-!
# Core divisibility from a path of forced primes

A divisor K of 2^a+1 supplies forced primes independently of σ*(c).
If every prime on a selected path avoids the core, their shifted product
occurs on the left of the full balance. An odd prime appearing at least
twice to exponent e must then occur to exponent at least e in the core.
-/

namespace Erdos1052.ForcedCore

variable {a c K : ℕ} {S D : Finset ℕ}

private theorem seedFactor_dvd (K c : ℕ) (D : Finset ℕ) :
    K * shifts D ∣ (K * sigma c) * shifts D := ⟨sigma c, by ring⟩

theorem seed_power_dvd_core (H : Completion a c S) (hK : K ∣ 2 ^ a + 1)
    (hD : D ⊆ S) {p e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : 2 ≤ e)
    (hw : p ^ e ∣ K * shifts D) : p ^ e ∣ c := by
  have hS : 0 < supportProd S := Finset.prod_pos fun q hq => (H.primes q hq).1.pos
  have hc := H.core_pos
  have hn : 2 * (2 ^ a * c) * supportProd S ≠ 0 := by positivity
  have hv := (hp.pow_dvd_iff_le_factorization hn).mp
    (hw.trans ((seedFactor_dvd K c D).trans (seedProduct_dvd H hD hK)))
  rw [odd_valuation H h2] at hv
  by_cases hpc : p ∣ c
  · have hps : p ∉ S := fun hin => (H.primes p hin).2 hpc
    exact (hp.pow_dvd_iff_le_factorization hc.ne').mpr (by simpa [hps] using hv)
  · rw [Nat.factorization_eq_zero_of_not_dvd hpc, zero_add] at hv
    split at hv <;> omega

/-- Checks a path and its terminal prime power without reading any part of c. -/
def checkPath (K : ℕ) (D : Finset ℕ) (path : List ℕ) (p e : ℕ) : Bool :=
  match path with
  | [] => trialPrime p && decide (p ≠ 2 ∧ 2 ≤ e ∧ p ^ e ∣ K * shifts D)
  | q :: tail => trialPrime q && decide (q ≠ 2 ∧ q ∣ K * shifts D) &&
      checkPath K (insert q D) tail p e

theorem path_alternative (H : Completion a c S) (hK : K ∣ 2 ^ a + 1) (hD : D ⊆ S)
    {path : List ℕ} {p e : ℕ} (ht : checkPath K D path p e = true) :
    (∃ q ∈ path, Nat.Prime q ∧ q ∣ c) ∨ p ^ e ∣ c := by
  induction path generalizing D with
  | nil =>
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact Or.inr (seed_power_dvd_core H hK hD (trialPrime_sound ht.1) ht.2.1 ht.2.2.1 ht.2.2.2)
  | cons q tail ih =>
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨htp, h2, hq⟩, hn⟩ := ht
    have prime := trialPrime_sound htp
    by_cases hc : q ∣ c
    · exact Or.inl ⟨q, List.mem_cons_self, prime, hc⟩
    · have hm := seed_forced_prime H hD hK prime h2 hc (hq.trans (seedFactor_dvd K c D))
      rcases ih (Finset.insert_subset hm hD) hn with ⟨r, hr, hp, hd⟩ | hd
      · exact Or.inl ⟨r, List.mem_cons_of_mem _ hr, hp, hd⟩
      · exact Or.inr hd

def demands (path : List ℕ) (p e : ℕ) : List ℕ := p^e :: path.map (· ^ 2)

/-- For a powerful core, each path prime that intercepts the trace costs
at least its square. Every completion pays one of the displayed divisors. -/
theorem path_divisor (H : Completion a c S) (hc : Powerful c) (hK : K ∣ 2 ^ a + 1)
    {path : List ℕ} {p e : ℕ} (ht : checkPath K ∅ path p e = true) :
    ∃ d ∈ demands path p e, d ∣ c := by
  rcases path_alternative H hK (Finset.empty_subset _) ht with ⟨q, hq, hp, hd⟩ | hd
  · have hv := hc q (Nat.mem_primeFactors.mpr ⟨hp, hd, H.core_pos.ne'⟩)
    exact ⟨q^2, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩),
      (hp.pow_dvd_iff_le_factorization H.core_pos.ne').mpr hv⟩
  · exact ⟨p^e, List.mem_cons_self, hd⟩

private def path3 : List ℕ := [641, 107, 6700417, 3350209, 335021]
private def path5 : List ℕ := [6700417, 3350209, 335021, 55837, 27919, 349]

set_option maxRecDepth 64000 in
private theorem path3_ok : checkPath (fermatSeed 5) ∅ path3 3 5 = true := by decide +kernel

set_option maxRecDepth 64000 in
private theorem path5_ok : checkPath (fermatSeed 5) ∅ path5 5 4 = true := by decide +kernel

/-- Two necessary divisibility conditions, valid for cores of any size.
A path can be intercepted by a core prime; otherwise it forces 3⁵ or 5⁴. -/
theorem fermatFive_core_divisors {m c : ℕ} {S : Finset ℕ}
    (H : Completion (2^5*(2*m+1)) c S) (hc : Powerful c) :
    (∃ d ∈ ([3^5, 641^2, 107^2, 6700417^2, 3350209^2, 335021^2] : List ℕ), d ∣ c) ∧
    (∃ e ∈ ([5^4, 6700417^2, 3350209^2, 335021^2, 55837^2, 27919^2, 349^2] : List ℕ),
      e ∣ c) := by
  exact ⟨path_divisor H hc (fermatSeed_dvd 5 m) path3_ok,
    path_divisor H hc (fermatSeed_dvd 5 m) path5_ok⟩

/-- Divisibility-minimal least common multiples of the two path demands. -/
def fermatFiveDivisors : List ℕ :=
  [3^5*5^4, 107^2*5^4, 3^5*349^2, 641^2*5^4, 107^2*349^2,
   641^2*349^2, 335021^2, 3^5*27919^2, 3^5*55837^2, 107^2*27919^2,
   3350209^2, 107^2*55837^2, 6700417^2, 641^2*27919^2, 641^2*55837^2]

private theorem combine_demands :
    (demands path3 3 5).all (fun d => (demands path5 5 4).all (fun e =>
      fermatFiveDivisors.any (fun z => decide (z ∣ Nat.lcm d e)))) = true := by decide +kernel

/-- At least one of fifteen explicit integers divides every powerful core
in this exponent class, with no upper bound on the core. -/
theorem fermatFive_divisor {m c : ℕ} {S : Finset ℕ}
    (H : Completion (2^5*(2*m+1)) c S) (hc : Powerful c) :
    ∃ z ∈ fermatFiveDivisors, z ∣ c := by
  obtain ⟨d, hd, hdc⟩ := path_divisor H hc (fermatSeed_dvd 5 m) path3_ok
  obtain ⟨e, he, hec⟩ := path_divisor H hc (fermatSeed_dvd 5 m) path5_ok
  have h := List.all_eq_true.mp (List.all_eq_true.mp combine_demands d hd) e he
  obtain ⟨z, hz, hdiv⟩ := List.any_eq_true.mp h
  exact ⟨z, hz, (of_decide_eq_true hdiv).trans (Nat.lcm_dvd hdc hec)⟩

/-- Every core below 107²·5⁴ in this exponent class is a multiple of 3⁵·5⁴. -/
theorem fermatFive_small_core_multiple {m c : ℕ} {S : Finset ℕ}
    (H : Completion (2^5*(2*m+1)) c S) (hc : Powerful c) (hcap : c < 7155625) :
    151875 ∣ c := by
  obtain ⟨d, hd, hdc⟩ := fermatFive_divisor H hc
  have hcut : fermatFiveDivisors.filter (fun n => n < 7155625) = [151875] := by decide +kernel
  have hin : d ∈ fermatFiveDivisors.filter (fun n => n < 7155625) :=
    List.mem_filter.mpr ⟨hd, by simpa using (Nat.le_of_dvd H.core_pos hdc).trans_lt hcap⟩
  rw [hcut, List.mem_singleton] at hin
  simpa [hin] using hdc

end Erdos1052.ForcedCore
