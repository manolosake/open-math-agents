import research.erdos1052.ForestCertificate
import research.erdos1052.ForcedCoreCensus

/-!
# Uniform exclusion of 662 of the 767 odd powerful cores up to one million

Eighteen of the 123 cores left by the forced-prime census violate the
multiplicative forest bound for every exponent from five onward. Direct
prime-capacity witnesses cover all four smaller positive exponents.
The remaining 105 form an explicit duplicate-free list of necessary candidates.

The initial closure computation is due to @edzhuang, note 196941.
The balance uses @Progren's factorization; the residual estimate develops
the Mersenne chain argument of S. W. Graham (1989).
-/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

private def forestProofs : List ForestCertificate := [
  ⟨4563, [3, 3, 3, 13, 13], [5, 7, 17], [13, 13], 7,
    [([5, 7, 17], 3), ([], 5), ([5, 7, 17], 3), ([], 17)]⟩,
  ⟨13689, [3, 3, 3, 3, 13, 13], [5, 17, 41, 7], [13, 13], 7,
    [([5, 17, 41], 3), ([], 5), ([5, 17], 3), ([], 17)]⟩,
  ⟨22707, [3, 3, 3, 29, 29], [7, 421, 211, 53], [29, 29], 9,
    [([7, 421, 211, 53], 3), ([5, 7, 421, 211, 53], 3), ([7, 421, 211, 53], 3), ([7, 17, 421, 211, 53], 3)]⟩,
  ⟨36963, [3, 3, 3, 37, 37], [5, 7, 137, 23], [37, 37], 10,
    [([5, 7, 137, 23], 3), ([], 5), ([5, 7, 137], 3), ([5, 7, 17, 137], 3)]⟩,
  ⟨38025, [3, 3, 5, 5, 13, 13], [17], [13], 3,
    [([17], 3), ([], 5), ([17], 3), ([], 17)]⟩,
  ⟨55125, [3, 3, 5, 5, 5, 7, 7], [], [7], 2,
    [([], 3), ([], 5), ([], 3), ([17], 3)]⟩,
  ⟨68121, [3, 3, 3, 3, 29, 29], [41, 421, 7, 211, 53], [29, 29], 9,
    [([41, 7, 421, 211, 53], 3), ([5, 41, 7, 421, 211, 53], 3), ([41, 7, 421, 211, 53], 3), ([17, 41, 7, 421, 211, 53], 3)]⟩,
  ⟨73441, [271, 271], [36721, 7, 43, 61, 11, 31, 3], [271, 271], 16,
    [([3, 36721, 7, 43, 11], 3), ([5, 3, 36721, 7, 43, 11], 3), ([], 3), ([17], 3)]⟩,
  ⟨75843, [3, 3, 3, 53, 53], [5, 7, 281, 47], [53, 53], 11,
    [([5, 7, 281, 47], 3), ([], 5), ([5, 7, 281], 3), ([5, 7, 17, 281], 3)]⟩,
  ⟨110889, [3, 3, 3, 3, 37, 37], [5, 41, 137, 7, 23], [37, 37], 10,
    [([5, 41, 7, 137, 23], 3), ([], 5), ([5, 41, 7, 137], 3), ([5, 17, 41, 7, 137], 3)]⟩,
  ⟨227529, [3, 3, 3, 3, 53, 53], [5, 41, 281, 7, 47], [53, 53], 11,
    [([5, 41, 7, 281, 47], 3), ([], 5), ([5, 41, 7, 281], 3), ([5, 17, 41, 7, 281], 3)]⟩,
  ⟨235225, [5, 5, 97, 97], [13, 941, 3, 7, 157, 79], [97, 97], 13,
    [([3, 13, 7, 941], 3), ([13, 7, 941, 3, 157, 79], 5), ([], 3), ([13, 7, 17], 3)]⟩,
  ⟨275427, [3, 3, 3, 101, 101], [7, 5101, 2551, 11, 29, 5], [101, 101], 13,
    [([7, 5101, 2551, 11, 29, 5], 3), ([5, 7, 5101, 2551, 11, 29], 5), ([7, 5101, 2551, 11, 29], 3), ([7, 17, 5101, 2551, 11, 29], 3)]⟩,
  ⟨308025, [3, 3, 5, 5, 37, 37], [13, 137, 7, 23], [37, 37], 10,
    [([13, 7, 137, 23], 3), ([], 5), ([13, 7, 137], 3), ([13, 7, 17, 137], 3)]⟩,
  ⟨469225, [5, 5, 137, 137], [13, 1877, 3, 7, 313, 157, 79], [137, 137], 14,
    [([3, 13, 7, 1877], 3), ([13, 7, 1877, 3, 313, 157, 79], 5), ([], 3), ([13, 7, 17], 3)]⟩,
  ⟨632025, [3, 3, 5, 5, 53, 53], [13, 281, 7, 47], [53, 53], 11,
    [([13, 7, 281, 47], 3), ([], 5), ([13, 7, 281], 3), ([13, 7, 17, 281], 3)]⟩,
  ⟨660969, [3, 3, 271, 271], [5, 36721, 7, 43, 61, 11, 31], [271, 271], 16,
    [([5, 36721, 7, 43, 11], 3), ([], 5), ([5], 3), ([5, 17], 3)]⟩,
  ⟨826281, [3, 3, 3, 3, 101, 101], [41, 5101, 7, 2551, 11, 29, 5], [101, 101], 13,
    [([41, 7, 5101, 2551, 11, 29, 5], 3), ([5, 41, 7, 5101, 2551, 11, 29], 5), ([41, 7, 5101, 2551, 11, 29], 3), ([17, 41, 7, 5101, 2551, 11, 29], 3)]⟩]

private theorem forestProofs_valid : forestProofs.all ForestCertificate.valid = true := by
  decide +kernel

def forestExcluded : List ℕ := forestProofs.map ForestCertificate.core

theorem forestExcluded_count : forestExcluded.length = 18 := by decide +kernel

theorem forestExcluded_nodup : forestExcluded.Nodup := by
  have hc : forestExcluded.IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp hc).imp (fun h => Nat.ne_of_lt h)

theorem forestExcluded_mem_remaining {c : ℕ} (hc : c ∈ forestExcluded) : c ∈ remaining := by
  have h : forestExcluded.all (fun n => remaining.contains n) = true := by decide +kernel
  simpa using List.all_eq_true.mp h c hc

theorem forestExcluded_no_balance {a c : ℕ} {S : Finset ℕ} (hm : c ∈ forestExcluded)
    (ha : 0 < a) (hc : Odd c) (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ 2^a*c) :
    sigma (2^a*c)*shifts S ≠ 2*(2^a*c)*supportProd S := by
  intro hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  apply t.no_completion (List.all_eq_true.mp forestProofs_valid t ht)
    (completion_of_balance ha hc hS hb) ha
  rintro q hq rfl
  exact (hS 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)

def excludedWithForest : List ℕ := excluded ++ forestExcluded

def forestRemaining : List ℕ := remaining.filter fun c => !(forestExcluded.contains c)

theorem excludedWithForest_count : excludedWithForest.length = 662 := by
  rw [excludedWithForest, List.length_append, excluded_count, forestExcluded_count]

theorem forestRemaining_count : forestRemaining.length = 105 := by decide +kernel

theorem forestRemaining_nodup : forestRemaining.Nodup := remaining_nodup.filter _

theorem excludedWithForest_nodup : excludedWithForest.Nodup := by
  refine List.nodup_append.mpr ⟨excluded_nodup, forestExcluded_nodup, ?_⟩
  intro x hx y hy
  exact (List.nodup_append.mp census_nodup).2.2 x hx y (forestExcluded_mem_remaining hy)

theorem mem_forestRemaining_iff {c : ℕ} :
    c ∈ forestRemaining ↔ c ∈ remaining ∧ c ∉ forestExcluded := by
  simp [forestRemaining]

theorem forest_census_nodup : (excludedWithForest ++ forestRemaining).Nodup := by
  refine List.nodup_append.mpr ⟨excludedWithForest_nodup, forestRemaining_nodup, ?_⟩
  rintro x hx y hy rfl
  obtain ⟨hr, hnew⟩ := mem_forestRemaining_iff.mp hy
  rcases List.mem_append.mp hx with ho | hn
  · exact (List.nodup_append.mp census_nodup).2.2 x ho x hr rfl
  · exact hnew hn

theorem mem_forest_census_iff {c : ℕ} :
    c ∈ excludedWithForest ++ forestRemaining ↔ Odd c ∧ c ≤ 1000000 ∧ Powerful c := by
  rw [← mem_census_iff, List.mem_append, List.mem_append, excludedWithForest,
    List.mem_append, mem_forestRemaining_iff]
  constructor
  · rintro ((h | h) | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr (forestExcluded_mem_remaining h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · by_cases hn : c ∈ forestExcluded
      · exact Or.inl (Or.inr hn)
      · exact Or.inr ⟨h, hn⟩

theorem excludedWithForest_no_balance {a c : ℕ} {S : Finset ℕ} (hm : c ∈ excludedWithForest)
    (ha : 0 < a) (hc : Odd c) (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ 2^a*c) :
    sigma (2^a*c)*shifts S ≠ 2*(2^a*c)*supportProd S := by
  rcases List.mem_append.mp hm with ho | hn
  · exact excluded_no_balance ho ha hc hS
  · exact forestExcluded_no_balance hn ha hc hS

/-- A balanced completion forces the repeated core into an explicit list of
105 values, uniformly over every positive exponent and every simple support. -/
theorem forestRemaining_of_balance {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hcap : c ≤ 1000000) (hpow : Powerful c)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ 2^a*c)
    (hb : sigma (2^a*c)*shifts S = 2*(2^a*c)*supportProd S) : c ∈ forestRemaining :=
  mem_forestRemaining_iff.mpr ⟨remaining_of_balance ha hc hcap hpow hS hb,
    fun hn => forestExcluded_no_balance hn ha hc hS hb⟩

end Erdos1052.ForcedCore
