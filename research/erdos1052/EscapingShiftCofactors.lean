import research.erdos1052.ShiftSeedCofactors

/-!
# Concentration of exponents in a limiting core-hitting sequence

A single core prime both leaves a valuation deficit throughout the limiting
support and constrains the escaping marked primes. On a subsequence the
same marked shift is always divisible by that prime. The part of the
exponent left after deleting all its powers tends to infinity.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

theorem escaping_core_hit_has_unbounded_prime_free_cofactor {c : ℕ} {a p r : ℕ → ℕ}
    {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (hc : Odd c) (members : ∀ n, p n ∈ S n ∧ r n ∈ S n)
    (odd : ∀ n, Odd (p n) ∧ Odd (r n)) (seed : ∀ n, p n*r n ∣ 2^(a n)+1)
    (hit : ∀ n, ¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)
    (hg : Tendsto (fun n => min (p n) (r n)) atTop atTop) (hs : SupportStabilizes S L) :
    ∃ t ∈ c.primeFactors, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ n, t ∣ 1+p (φ n)) ∨ (∀ n, t ∣ 1+r (φ n))) ∧
      Tendsto (fun n => ordCompl[t] (a (φ n))) atTop atTop ∧
      ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → (sigma c*shifts D).factorization t < c.factorization t := by
  classical
  have ex : ∃ᶠ n in atTop, ∃ t ∈ c.primeFactors, t ∣ 1+p n ∨ t ∣ 1+r n :=
    (Eventually.of_forall fun n => core_hit_prime hc (hit n)).frequently
  obtain ⟨t,ht,often⟩ := (frequently_exists_finset c.primeFactors).mp ex
  have select : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∀ n,t ∣ 1+p (φ n)) ∨ (∀ n,t ∣ 1+r (φ n))) := by
    rcases frequently_or_distrib.mp often with left | right
    · obtain ⟨φ,mono,all⟩ := extraction_of_frequently_atTop left
      exact ⟨φ,mono,Or.inl all⟩
    · obtain ⟨φ,mono,all⟩ := extraction_of_frequently_atTop right
      exact ⟨φ,mono,Or.inr all⟩
  obtain ⟨φ,mono,side⟩ := select
  refine ⟨t,ht,φ,mono,side,?_,recurring_shift_prime_deficit H hc members hg hs ht often⟩
  obtain ⟨tp,tc,_⟩ := Nat.mem_primeFactors.mp ht
  have bound (n : ℕ) : min (p (φ n)) (r (φ n)) ≤ 2^(ordCompl[t] (a (φ n)))+1 := by
    rcases side with left | right
    · exact (min_le_left ..).trans (shift_seed_bound tp (hc.of_dvd_nat tc)
        ((H _).primes _ (members _).1).1 (odd _).1 (left n) ((dvd_mul_right _ _).trans (seed _)))
    · exact (min_le_right ..).trans (shift_seed_bound tp (hc.of_dvd_nat tc)
        ((H _).primes _ (members _).2).1 (odd _).2 (right n) ((dvd_mul_left _ _).trans (seed _)))
  apply tendsto_atTop.mpr
  intro B
  have grow : Tendsto (fun n => min (p (φ n)) (r (φ n))) atTop atTop := hg.comp mono.tendsto_atTop
  filter_upwards [grow.eventually (eventually_gt_atTop (2^B+1))] with n hn
  by_contra! small
  have cmp := Nat.pow_le_pow_right (by decide : 0<2) small.le
  have lim := bound n
  omega

/-- It suffices to bound the prime-free exponent on the indices where the
specified deficient core prime actually occurs in a marked shift. -/
theorem bounded_prime_free_cofactors_exclude_escape {c : ℕ} {a p r : ℕ → ℕ}
    {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (hc : Odd c) (members : ∀ n, p n ∈ S n ∧ r n ∈ S n)
    (odd : ∀ n, Odd (p n) ∧ Odd (r n)) (seed : ∀ n, p n*r n ∣ 2^(a n)+1)
    (hit : ∀ n, ¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c) (hs : SupportStabilizes S L)
    (bounded : ∀ t ∈ c.primeFactors,
      (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → (sigma c*shifts D).factorization t < c.factorization t) →
      ∃ B : ℕ, ∀ᶠ n in atTop, (t ∣ 1+p n ∨ t ∣ 1+r n) → ordCompl[t] (a n) ≤ B) :
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop := by
  intro escape
  obtain ⟨t,ht,φ,mono,side,grows,deficit⟩ :=
    escaping_core_hit_has_unbounded_prime_free_cofactor H hc members odd seed hit escape hs
  obtain ⟨B,cap⟩ := bounded t ht deficit
  have cap' := mono.tendsto_atTop.eventually cap
  obtain ⟨n,large,small⟩ := ((grows.eventually (eventually_gt_atTop B)).and cap').exists
  apply large.not_ge
  exact small (side.elim (fun left => Or.inl (left n)) (fun right => Or.inr (right n)))

end Erdos1052.ForcedCore
