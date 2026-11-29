import research.erdos1052.MersennePairAlternatives
import research.erdos1052.VerifiedCoreHit

/-!
# Three remaining conditions for fixed-core exponent finiteness

The two forest cases arose from the core-hitting seed-pair problem. At
the level of the original fixed-core exponent question, the infinite
Mersenne case follows from two bounds already present on other branches.
The finite-chain obstruction, the pure seed-pair bound and the shift-pair
bound are together equivalent to finiteness of admissible exponents.

The original reduction to prime-pair bounds is @ubuwaits's. We use
@eltociear's split for complementary pairs. Its complementary step was
solved by @Genbox and shortened by @MattGaiser. Here the existing
seed-forcing and squarefree lemmas give that step within the shared
research namespace. Other inputs are @DPS0340's core-hit/pure
split, @Progren's Mersenne count, and our verified forest extraction.
-/

namespace Erdos1052.ForcedCore

private theorem finite_exponents_give_bound (h : OMA.R_Erdos1052_erdos_1052_R2.H2)
    {c : ℕ} (hc : Odd c) (powerful : ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) :
    ∃ A : ℕ, ∀ a S, SeedSupportData c a S → a ≤ A := by
  obtain ⟨A,cap⟩ := (h c hc powerful).bddAbove
  exact ⟨A,fun a S D => cap ⟨D.exponent,S,D.size,D.range,D.primes,D.balance⟩⟩

theorem finite_exponents_give_registered_pair_bounds
    (h : OMA.R_Erdos1052_erdos_1052_R2.H2) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H1 ∧ OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H2 := by
  constructor
  · intro c hc powerful
    obtain ⟨A,cap⟩ := finite_exponents_give_bound h hc powerful
    refine ⟨2^A+1,?_⟩
    intro a S b u ha sz ran pr bal p r pp rp div
    let D : SeedSupportData c a S := ⟨ha,sz,ran,pr,bal⟩
    have pd := (dvd_mul_right p r).trans div
    exact (min_le_left p r).trans ((Nat.le_of_dvd (by positivity) pd).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (cap a S D)) 1))
  · intro c hc powerful
    obtain ⟨A,cap⟩ := finite_exponents_give_bound h hc powerful
    refine ⟨1+(2^A+1)*sigma c,?_⟩
    intro a S b u ha sz ran pr bal q qm p r pp rp div
    let D : SeedSupportData c a S := ⟨ha,sz,ran,pr,bal⟩
    have sq := (Finset.mem_Icc.mp (D.range qm)).2
    change q ≤ ∏ v ∈ (2^a*c).primeFactors, (1+v^(2^a*c).factorization v) at sq
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega) hc] at sq
    have part : 2^a+1 ≤ 2^A+1 := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (cap a S D)) 1
    have qb := sq.trans (Nat.mul_le_mul_right (sigma c) part)
    have pd := Nat.le_of_dvd (show 0<1+q by omega) ((dvd_mul_right p r).trans div)
    exact (min_le_left p r).trans (pd.trans (Nat.add_le_add_left qb 1))

private theorem seed_pair_bound_gives_both_marked_cases
    (seed : OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H1) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H1 ∧
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2 := by
  constructor <;> intro c hc powerful
  all_goals
    obtain ⟨B,cap⟩ := seed c hc powerful
    refine ⟨B,?_⟩
    intro a S b u ha sz ran pr bal p r pp rp div
    repeat' intro
    exact cap a S ha sz ran pr bal p r pp rp div

private theorem complementary_seed_bound : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H2 := by
  intro c hc powerful a S b u ha sz ran pr bal p r pp rp div other
  let D : SeedSupportData c a S := ⟨ha,sz,ran,pr,bal⟩
  have H := D.completion hc
  have pos : 0<a := by omega
  by_contra! large
  have member (q : ℕ) (prime : q.Prime) (big : c<q) (seed : q ∣ 2^a+1) : q ∈ S :=
    seed_forced_prime H (Finset.empty_subset S) (dvd_refl (2^a+1)) prime
      (fun eq => (exponent_seed_odd pos).not_two_dvd_nat (eq ▸ seed))
      (fun qc => big.not_ge (Nat.le_of_dvd hc.pos qc))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seed _) _)
  have pm := member p pp (large.trans_le (min_le_left ..)) ((dvd_mul_right p r).trans div)
  have rm := member r rp (large.trans_le (min_le_right ..)) ((dvd_mul_left r p).trans div)
  exact other ⟨pm,rm,fun eq => support_seed_square_excluded H pm (D.not_two p pm) (eq ▸ div)⟩

theorem fixed_core_finiteness_iff_three_cases :
    OMA.R_Erdos1052_erdos_1052_R2.H2 ↔
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H2 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H3 := by
  constructor
  · intro finite
    obtain ⟨seed,shift⟩ := finite_exponents_give_registered_pair_bounds finite
    obtain ⟨hit,pure⟩ := seed_pair_bound_gives_both_marked_cases seed
    exact ⟨pure,shift,(core_hitting_bound_iff_two_forest_cases.mp hit).2⟩
  · rintro ⟨pure,shift,chains⟩
    have mersenne := pure_and_shift_pair_bounds_exclude_infinite_mersenne_case pure shift
    have hit := core_hitting_bound_iff_two_forest_cases.mpr ⟨mersenne,chains⟩
    have marked := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.main hit pure
    have seed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.main marked complementary_seed_bound
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2.main seed shift

end Erdos1052.ForcedCore
