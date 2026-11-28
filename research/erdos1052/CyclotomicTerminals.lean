import research.erdos1052.ExponentFactorBudget
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# A divisor-count lower bound for the number of Mersenne support primes

For a=2^s m with m odd, the a-th seed 2^a+1 has at least as many odd
prime factors, counted with multiplicity, as m has positive divisors.
Each d dividing m contributes the nontrivial factor Φ_(2^(s+1)d)(2).
Combining this with the exact completion identity gives a bound for an
individual support, including all odd multiplicities of the core and
of its unitary divisor sum. The final theorem directly uses @Progren's
omega_conservation, based on @witeg4 and @ubuwaits.
-/

namespace Erdos1052.ForcedCore

open Polynomial

noncomputable def cyclotomicAtTwo (d : ℕ) : ℕ := ((cyclotomic d ℤ).eval 2).natAbs

private theorem full_cyclotomic_product {a : ℕ} (ha : 0<a) :
    (∏ d ∈ a.divisors, cyclotomicAtTwo d) = 2^a-1 := by
  have h := congrArg (Polynomial.eval (2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one ha ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at h
  have hc : (∏ d ∈ a.divisors, (cyclotomic d ℤ).eval 2) = ((2^a-1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ (2:ℕ)^a)]
    push_cast
    exact h
  calc
    _ = Int.natAbs (∏ d ∈ a.divisors, (cyclotomic d ℤ).eval 2) :=
      (map_prod Int.natAbsHom (fun d => (cyclotomic d ℤ).eval 2) a.divisors).symm
    _ = _ := by rw [hc,Int.natAbs_natCast]

theorem seed_cyclotomic_product {a : ℕ} (ha : 0<a) :
    (∏ d ∈ (2*a).divisors \ a.divisors, cyclotomicAtTwo d) = 2^a+1 := by
  have sub := Nat.divisors_subset_of_dvd (by positivity : 2*a ≠ 0) (dvd_mul_left a 2)
  have eq := Finset.prod_sdiff (f := cyclotomicAtTwo) sub
  rw [full_cyclotomic_product ha,full_cyclotomic_product (by omega)] at eq
  have large : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) ha.ne'
  have subone := Nat.sub_add_cancel large.le
  have subsquare := Nat.sub_add_cancel (show 0 < (2:ℕ)^a*2^a by positivity)
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt large)
  rw [eq,two_mul,pow_add]
  nlinarith

theorem new_exponent_divisors_le_seed_factors {a : ℕ} (ha : 0<a) :
    ((2*a).divisors \ a.divisors).card ≤ oddFactorCount (2^a+1) := by
  classical
  let D := (2*a).divisors \ a.divisors
  have big (d : ℕ) (hd : d ∈ D) : 1 < cyclotomicAtTwo d := by
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hd
    have pos := Nat.pos_of_mem_divisors hm
    have ne : d ≠ 1 := by
      rintro rfl
      exact hn (Nat.mem_divisors.mpr ⟨one_dvd _,ha.ne'⟩)
    exact sub_one_lt_natAbs_cyclotomic_eval (q := 2) (by omega : 1<d) (by decide)
  have eq : (∏ d ∈ D, cyclotomicAtTwo d)=2^a+1 := seed_cyclotomic_product ha
  have div (d : ℕ) (hd : d ∈ D) : cyclotomicAtTwo d ∣ 2^a+1 := eq ▸ Finset.dvd_prod_of_mem _ hd
  calc
    D.card = ∑ _d ∈ D, (1 : ℕ) := by simp
    _ ≤ ∑ d ∈ D, oddFactorCount (cyclotomicAtTwo d) := Finset.sum_le_sum fun d hd =>
      oddFactorCount_pos_of_odd (big d hd) ((exponent_seed_odd ha).of_dvd_nat (div d hd))
    _ = _ := by rw [← oddFactorCount_prod D _ (fun d hd => (big d hd).le.trans' (by decide : 0<1)),eq]

theorem oddpart_divisor_gives_index {s m d : ℕ} (odd : Odd m) (hd : d ∈ m.divisors) :
    2^(s+1)*d ∈ (2*(2^s*m)).divisors \ (2^s*m).divisors := by
  obtain ⟨div,hm⟩ := Nat.mem_divisors.mp hd
  apply Finset.mem_sdiff.mpr
  constructor
  · apply Nat.mem_divisors.mpr
    refine ⟨?_,by positivity⟩
    have e : 2*(2^s*m)=2^(s+1)*m := by rw [pow_succ]; ring
    rw [e]
    exact Nat.mul_dvd_mul_left _ div
  · intro ht
    have top : 2^(s+1) ∣ 2^s*m := (dvd_mul_right (2^(s+1)) d).trans (Nat.mem_divisors.mp ht).1
    rw [pow_succ] at top
    exact odd.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(2:ℕ)^s) top)

private theorem oddpart_divisor_card_le_new {s m : ℕ} (odd : Odd m) :
    m.divisors.card ≤ ((2*(2^s*m)).divisors \ (2^s*m).divisors).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun d => 2^(s+1)*d)
  · exact fun _ hd => oddpart_divisor_gives_index odd hd
  · intro d _ e _ h
    exact Nat.mul_left_cancel (by positivity : 0<(2:ℕ)^(s+1)) h

theorem oddpart_divisor_count_le_seed {a : ℕ} (ha : 0<a) :
    (ordCompl[2] a).divisors.card ≤ oddFactorCount (2^a+1) := by
  have odd : Odd (ordCompl[2] a) := Nat.not_even_iff_odd.mp fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (even_iff_two_dvd.mp h)
  have fewer := oddpart_divisor_card_le_new (s := a.factorization 2) odd
  rw [Nat.ordProj_mul_ordCompl_eq_self] at fewer
  exact fewer.trans (new_exponent_divisors_le_seed_factors ha)

theorem divisor_count_mersenne_bound {a c : ℕ} {S : Finset ℕ} (ha : 0<a)
    (H : Completion a c S) (ho : ∀ q ∈ S, q ≠ 2) :
    (ordCompl[2] a).divisors.card + oddFactorCount (sigma c) ≤
      oddFactorCount c + (terminalSet S).card :=
  (Nat.add_le_add_right (oddpart_divisor_count_le_seed ha) _).trans (exponent_seed_factor_budget H ho)


/-- The cyclotomic divisor bound in the upstream conservation law, keeping
the full shift-branching term proved by @Progren. -/
theorem divisor_count_with_shift_branching {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (pr : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (balance : sigma (2^a*c)*shifts S = 2*(2^a*c)*supportProd S) :
    (ordCompl[2] a).divisors.card + ArithmeticFunction.cardFactors (ordCompl[2] (sigma c)) +
      (∑ q ∈ S, (ArithmeticFunction.cardFactors (ordCompl[2] (1+q))-1)) ≤
      (S.filter (fun q => ordCompl[2] (1+q)=1)).card + ArithmeticFunction.cardFactors c := by
  have cons := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.omega_conservation ha hc pr balance
  have h := oddpart_divisor_count_le_seed ha
  have same : oddFactorCount (2^a+1) = ArithmeticFunction.cardFactors (2^a+1) := by
    rw [oddFactorCount,ArithmeticFunction.cardFactors_apply]
    apply congrArg List.length
    apply List.filter_eq_self.mpr
    intro q hq
    have ne := (exponent_seed_odd ha).ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hq)
    simpa using ne
  rw [same] at h
  change _ = ArithmeticFunction.cardFactors (2^a+1) +
    ArithmeticFunction.cardFactors (ordCompl[2] (sigma c)) +
    (∑ q ∈ S, (ArithmeticFunction.cardFactors (ordCompl[2] (1+q))-1)) at cons
  omega

end Erdos1052.ForcedCore
