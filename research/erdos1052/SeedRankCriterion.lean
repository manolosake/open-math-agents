import research.erdos1052.SupportRank
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1

/-!
# The registered two-seed bound is equivalent to a rank condition

For a fixed odd powerful core, all but at most one simple prime divisor of
the seed must lie in a uniformly bounded initial segment of the increasing
support. The reverse implication uses the size bound at each fixed rank.
The registered reduction and its hypotheses are due to @eltociear.
-/

namespace Erdos1052.ForcedCore

def lateSeeds (a K : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun p => p ∣ 2^a+1 ∧ K < supportRank S p

def seedRankCondition : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 (sigma (2^a*c)) →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) →
      sigma (2^a*c)*shifts S = 2*(2^a*c)*supportProd S → (lateSeeds a K S).card ≤ 1

theorem registered_pair_iff_rank :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1 ↔ seedRankCondition := by
  constructor
  · intro h c hc hpow
    obtain ⟨B,hB⟩ := h c hc hpow
    refine ⟨B, ?_⟩
    intro a S ha hcard hsub hS he
    apply Finset.card_le_one.mpr
    intro p hp r hr
    obtain ⟨ps,pd,pl⟩ := Finset.mem_filter.mp hp
    obtain ⟨rs,rd,rl⟩ := Finset.mem_filter.mp hr
    by_contra hne
    have pp := (hS p ps).1
    have rp := (hS r rs).1
    have pair := (Nat.coprime_primes pp rp).mpr hne
    have hmin := hB a S ha hcard hsub hS he p r pp rp (pair.mul_dvd_of_dvd_of_dvd pd rd) ps rs hne
    have hp' := pl.trans_le (supportRank_le_value S p)
    have hr' := rl.trans_le (supportRank_le_value S r)
    omega
  · intro h c hc hpow
    obtain ⟨K,hK⟩ := h c hc hpow
    refine ⟨supportRankBound c (K+1), ?_⟩
    intro a S b u ha hcard hsub hS he p r pp rp pair ps rs hne
    have count := hK a S ha hcard hsub hS he
    have H : Completion a c S := completion_of_balance (by omega) hc hS he
    have ho : ∀ q ∈ S, q ≠ 2 := by
      rintro q hq rfl
      exact (hS 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
    have small (q : ℕ) (hq : q ∈ S) (hk : supportRank S q ≤ K) : q ≤ supportRankBound c (K+1) :=
      (prime_le_bound_of_rank H ho hq).trans (supportRankBound_mono c (by omega))
    by_cases hp : supportRank S p ≤ K
    · exact (min_le_left _ _).trans (small p ps hp)
    · have hr : supportRank S r ≤ K := by
        by_contra! hn
        have pm : p ∈ lateSeeds a K S := Finset.mem_filter.mpr
          ⟨ps,(dvd_mul_right p r).trans pair,by omega⟩
        have rm : r ∈ lateSeeds a K S := Finset.mem_filter.mpr
          ⟨rs,(dvd_mul_left r p).trans pair,hn⟩
        exact hne (Finset.card_le_one.mp count p pm r rm)
      exact (min_le_right _ _).trans (small r rs hr)

end Erdos1052.ForcedCore
