import research.erdos1052.CyclotomicGrowth
import research.erdos1052.PureExponentProfile

/-!
# Distinct large seed primes from individual cyclotomic indices

A small cyclotomic value can only have an index dividing an explicit
factorial. Each remaining index in the exponent seed supplies a distinct
large support prime. Consequently, if the registered pairs are bounded
at c, at most R+1 of the exponent's cyclotomic indices lie outside one
fixed divisor set. If a=2^s k u and 2^(s+1) k already lies outside that
set, the entire cofactor u has at most R+1 divisors.
-/

namespace Erdos1052.ForcedCore

def seedIndexCutoff (c B : ℕ) : ℕ := (2*smallSeedProduct c B).factorial

def seedIndicesOutside (a L : ℕ) : Finset ℕ :=
  ((2*a).divisors \ a.divisors).filter fun i => ¬ i ∣ L

theorem outside_indices_give_large_seeds {a c B : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) (ho : ∀ q ∈ S, q ≠ 2) :
    (seedIndicesOutside a (seedIndexCutoff c B)).card ≤ ((seedSupport a S).filter (B<·)).card := by
  classical
  let U := seedIndicesOutside a (seedIndexCutoff c B)
  let xs := U.toList.map cyclotomicAtTwo
  have sub : U ⊆ (2*a).divisors \ a.divisors := Finset.filter_subset _ _
  have small (i : ℕ) (hi : i ∈ U) : smallSeedProduct c B < cyclotomicAtTwo i := by
    by_contra! bad
    exact (Finset.mem_filter.mp (show i ∈ seedIndicesOutside a (seedIndexCutoff c B) from hi)).2
      (index_dvd_factorial_of_cyclotomic_le (Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp (sub hi)).1) bad)
  have div : xs.prod ∣ 2^a+1 := by
    rw [← seed_cyclotomic_product ha]
    change (U.toList.map cyclotomicAtTwo).prod ∣ _
    rw [Finset.prod_map_toList]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  have large (x : ℕ) (hx : x ∈ xs) : smallSeedProduct c B < x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact small i (Finset.mem_toList.mp hi)
  obtain ⟨T,card,prop⟩ := large_blocks_have_distinct_primes H ha ho xs div large
  have into : T ⊆ (seedSupport a S).filter (B<·) := by
    intro q hq
    obtain ⟨hm,lo,hd⟩ := prop q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,hd.trans div⟩,lo⟩
  simpa [card,xs,U] using Finset.card_le_card into

theorem pure_pair_bound_limits_indices {c a B : ℕ} {S : Finset ℕ} (D : SeedSupportData c a S)
    (hc : Odd c) (hB : 3≤B) (bound : ∀ p r, PureSeedExample c a S p r → min p r ≤ B) :
    (seedIndicesOutside a (seedIndexCutoff c B)).card + oddFactorCount (Nat.gcd c (2^a+1)) ≤
      remainingCoreFactors c+1 := by
  have raw := outside_indices_give_large_seeds (B := B) (D.completion hc)
    (by have := D.exponent; omega) D.not_two
  have hits := large_seed_count_by_pure (B := B) (D.completion hc) hc
  have pure := at_most_one_pure_seed_above_bound D hc hB bound
  unfold remainingCoreFactors
  omega

theorem odd_cofactor_divisors_le_outside_indices {L s k u : ℕ} (odd : Odd (k*u))
    (outside : ¬ 2^(s+1)*k ∣ L) :
    u.divisors.card ≤ (seedIndicesOutside (2^s*(k*u)) L).card := by
  classical
  have kp : 0<k := Nat.pos_of_mul_pos_right odd.pos
  apply Finset.card_le_card_of_injOn (fun t => 2^(s+1)*(k*t))
  · intro t ht
    have div := Nat.mem_divisors.mp ht
    have idx := oddpart_divisor_gives_index (s := s) odd (d := k*t)
      (Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ div.1,odd.pos.ne'⟩)
    apply Finset.mem_filter.mpr
    refine ⟨idx,?_⟩
    intro hd
    apply outside
    exact dvd_trans (by rw [← Nat.mul_assoc]; exact dvd_mul_right _ _ : 2^(s+1)*k ∣ 2^(s+1)*(k*t)) hd
  · intro d _ e _ eq
    exact Nat.mul_left_cancel kp (Nat.mul_left_cancel (by positivity : 0<(2:ℕ)^(s+1)) eq)

theorem registered_pure_bound_cyclotomic_indices
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2) {c : ℕ}
    (hc : Odd c) (powerful : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    ∃ L : ℕ, 0<L ∧ ∀ a S, SeedSupportData c a S →
      (seedIndicesOutside a L).card + oddFactorCount (Nat.gcd c (2^a+1)) ≤ remainingCoreFactors c+1 := by
  obtain ⟨b,hb⟩ := registered_pure_seed_examples.mp h c hc powerful
  let B := max 3 b
  refine ⟨seedIndexCutoff c B,Nat.factorial_pos _,?_⟩
  intro a S D
  exact pure_pair_bound_limits_indices D hc (le_max_left ..) fun p r w =>
    (hb a S p r w).trans (le_max_right ..)

theorem registered_pure_bound_divisors_of_cofactor
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2) {c : ℕ}
    (hc : Odd c) (powerful : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    ∃ L : ℕ, 0<L ∧ ∀ s k u S, Odd (k*u) → SeedSupportData c (2^s*(k*u)) S →
      (¬ 2^(s+1)*k ∣ L) →
      u.divisors.card + oddFactorCount (Nat.gcd c (2^(2^s*(k*u))+1)) ≤ remainingCoreFactors c+1 := by
  obtain ⟨L,pos,bound⟩ := registered_pure_bound_cyclotomic_indices h hc powerful
  refine ⟨L,pos,?_⟩
  intro s k u S odd D outside
  exact (Nat.add_le_add_right (odd_cofactor_divisors_le_outside_indices odd outside) _).trans (bound _ S D)

end Erdos1052.ForcedCore
