import research.erdos1052.LargeIndexSeeds

/-!
# An eventual divisor-count bound depending only on the core

For a=2^s m, pair d|m with m/d. If both associated cyclotomic indices
divide L, then a divides L². Outside that finite exceptional divisor
set, at least half of the divisors therefore supply large seed primes.
If the registered pure pairs are bounded, the eventual divisor-count
bound is 2(R+1), independent of the size of the hypothesized pair bound.
-/

namespace Erdos1052.ForcedCore

theorem complementary_indices_cover_divisors {L s m : ℕ} (odd : Odd m)
    (outside : ¬ 2^s*m ∣ L^2) :
    m.divisors.card ≤ 2*(seedIndicesOutside (2^s*m) L).card := by
  classical
  let f := fun d : ℕ => 2^(s+1)*d
  let U := seedIndicesOutside (2^s*m) L
  have inj {d e : ℕ} (eq : f d = f e) : d=e :=
    Nat.mul_left_cancel (by positivity : 0<(2:ℕ)^(s+1)) eq
  have inside (d : ℕ) (hd : d ∈ m.divisors) (notdiv : ¬ f d ∣ L) : f d ∈ U :=
    Finset.mem_filter.mpr ⟨oddpart_divisor_gives_index odd hd,notdiv⟩
  have first : (m.divisors.filter (fun d => ¬ f d ∣ L)).card ≤ U.card :=
    Finset.card_le_card_of_injOn f (fun d hd => inside d (Finset.mem_filter.mp hd).1
      (Finset.mem_filter.mp hd).2) (fun _ _ _ _ eq => inj eq)
  have second : (m.divisors.filter (fun d => f d ∣ L)).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun d => f (m/d))
    · intro d hd
      obtain ⟨hm,one⟩ := Finset.mem_filter.mp hd
      have div := (Nat.mem_divisors.mp hm).1
      apply inside _ (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd div,odd.pos.ne'⟩)
      intro two
      apply outside
      have divides : 2^s*m ∣ f d*f (m/d) := by
        refine ⟨2^(s+1)*2,?_⟩
        calc
          _ = (2^(s+1)*2^(s+1))*(d*(m/d)) := by dsimp [f]; ring
          _ = _ := by rw [Nat.mul_div_cancel' div]; simp only [pow_succ]; ring
      simpa [pow_two] using divides.trans (Nat.mul_dvd_mul one two)
    · intro d hd e he eq
      have divisions := congrArg (fun t => m/t) (inj eq)
      simpa only [Nat.div_div_self (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 odd.pos.ne',
        Nat.div_div_self (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1 odd.pos.ne'] using divisions
  have split := Finset.card_filter_add_card_filter_not (s := m.divisors) (fun d => f d ∣ L)
  change m.divisors.card ≤ 2*U.card
  omega

theorem many_divisors_outside_finite_set_force_pair {a c B : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (hB : 3≤B)
    (outside : ¬ a ∣ (seedIndexCutoff c B)^2)
    (many : 2*(remainingCoreFactors c+1) < (ordCompl[2] a).divisors.card +
      2*oddFactorCount (Nat.gcd c (2^a+1))) :
    ∃ p r : ℕ, PureSeedExample c a S p r ∧ B < min p r := by
  have ha : 0<a := by have := D.exponent; omega
  have odd : Odd (ordCompl[2] a) := Nat.not_even_iff_odd.mp fun e =>
    Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (even_iff_two_dvd.mp e)
  have decomp := Nat.ordProj_mul_ordCompl_eq_self a 2
  have cover := complementary_indices_cover_divisors (s := a.factorization 2) odd (decomp ▸ outside)
  rw [decomp] at cover
  by_contra! none
  have bound := pure_pair_bound_limits_indices D hc hB none
  omega

theorem registered_pure_bound_eventual_divisor_count
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2) {c : ℕ}
    (hc : Odd c) (powerful : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    ∃ F : ℕ, 0<F ∧ ∀ a S, SeedSupportData c a S → (¬ a ∣ F) →
      (ordCompl[2] a).divisors.card + 2*oddFactorCount (Nat.gcd c (2^a+1)) ≤ 2*(remainingCoreFactors c+1) := by
  obtain ⟨b,hb⟩ := registered_pure_seed_examples.mp h c hc powerful
  let B := max 3 b
  refine ⟨(seedIndexCutoff c B)^2,pow_pos (Nat.factorial_pos _) _,?_⟩
  intro a S D outside
  by_contra! many
  obtain ⟨p,r,w,big⟩ := many_divisors_outside_finite_set_force_pair D hc (le_max_left ..) outside many
  exact big.not_ge ((hb a S p r w).trans (le_max_right ..))

end Erdos1052.ForcedCore
