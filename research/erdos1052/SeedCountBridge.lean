import research.erdos1052.PureExponentProfile

/-!
# Relating two registered reductions of Erdős 1052

In @Progren's seed-count step, it suffices to count the support seed
primes whose shifts miss the core. The total number of the others is
bounded by the core balance. In particular @DPS0340's bound on the
smaller of two distinct pure seeds implies this registered seed-count
step. @Progren's independent shift-branching step is still needed for
the resulting bound on the number of Mersenne members.
-/

namespace Erdos1052.ForcedCore

theorem seed_count_le_pure_count_add_core {c a : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (hc : Odd c) :
    (seedSupport a S).card + oddFactorCount (Nat.gcd c (2^a+1)) ≤
      (pureSeedSupport c a S).card + remainingCoreFactors c := by
  let T := seedSupport a S
  have core := core_hit_count_budget H hc (T := T) (Finset.filter_subset _ _)
  have split := Finset.card_filter_add_card_filter_not (s := T) (fun q => Nat.Coprime (1+q) c)
  change (pureSeedSupport c a S).card + _ = T.card at split
  unfold remainingCoreFactors
  change T.card+_ ≤ _
  omega

theorem registered_seed_count_iff_count_pure :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H1 ↔
      ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
        ∃ K : ℕ, ∀ a S, SeedSupportData c a S → (pureSeedSupport c a S).card ≤ K := by
  constructor
  · intro h c hc powerful
    obtain ⟨K,bound⟩ := h c hc powerful
    refine ⟨K,?_⟩
    intro a S D
    exact (Finset.card_le_card (Finset.filter_subset _ (seedSupport a S))).trans
      (bound a S D.exponent D.size D.range D.primes D.balance)
  · intro h c hc powerful
    obtain ⟨K,bound⟩ := h c hc powerful
    refine ⟨K+remainingCoreFactors c,?_⟩
    intro a S
    dsimp only
    intro ha size range primes balance
    let D : SeedSupportData c a S := ⟨ha,size,range,primes,balance⟩
    have all := seed_count_le_pure_count_add_core (D.completion hc) hc
    have lim := bound a S D
    change (seedSupport a S).card ≤ _
    omega

theorem registered_pure_implies_registered_seed_count
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H1 := by
  apply registered_seed_count_iff_count_pure.mpr
  intro c hc powerful
  obtain ⟨b,hb⟩ := registered_pure_seed_examples.mp h c hc powerful
  let B := max 3 b
  refine ⟨Nat.primeCounting B+1,?_⟩
  intro a S D
  let U := pureSeedSupport c a S
  have high : (U.filter (B<·)).card ≤ 1 := at_most_one_pure_seed_above_bound D hc (le_max_left ..)
    fun p r w => (hb a S p r w).trans (le_max_right ..)
  have low : (U.filter (fun q => ¬ B<q)).card ≤ Nat.primeCounting B := pure_seeds_below_cutoff D B
  have split := Finset.card_filter_add_card_filter_not (s := U) (fun q => B<q)
  change U.card ≤ _
  omega

theorem pure_and_branching_bounds_control_mersennes
    (pure : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2)
    (branching : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H2) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 :=
  OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.main (registered_pure_implies_registered_seed_count pure) branching

end Erdos1052.ForcedCore
