import research.erdos1052.PureSeedExamples
import research.erdos1052.SmoothExponents
import research.erdos1052.CyclotomicTerminals

/-!
# Constraints on an escaping pair in the registered core-coprime case

The statement is the pure H2 of @DPS0340's reduction. A counterexample
would give a fixed-core stabilized sequence of genuine examples. When its
limit has only finitely many Mersenne primes, a single finite exceptional
set controls all small shift divisors and all recurring exponent divisors.
There is a subsequence on which every pair of exponent seeds has its gcd
dividing the same fixed integer.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

private theorem pure_completion_data {c a p r : ℕ} {S : Finset ℕ} (hc : Odd c)
    (w : PureSeedExample c a S p r) :
    Completion a c S ∧ 0 < a ∧ (∀ q ∈ S, q ≠ 2) ∧ p*r ∣ 2^a+1 ∧
      p ∈ S ∧ r ∈ S ∧ Nat.Coprime (1+p) c ∧ Nat.Coprime (1+r) c := by
  obtain ⟨ha,_,bound,eq,_,_,pair,pm,rm,_,_,_,_,_,pc,rc,_⟩ := w
  refine ⟨completion_of_balance (by omega) hc (fun q hq => (bound q hq).2.2) eq,
    by omega,?_,pair,pm,rm,pc,rc⟩
  intro q hq
  have := (bound q hq).1
  omega

theorem registered_pure_failure_stabilizes
    (fail : ¬OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2) :
    ∃ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
      Odd c ∧ (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) ∧
      (∀ n, PureSeedExample c (a n) (S n) (p n) (r n)) ∧
      Tendsto a atTop atTop ∧ Tendsto (fun n => min (p n) (r n)) atTop atTop ∧
      SupportStabilizes S L ∧ LimitingSupport c L := by
  classical
  have unbounded : ¬∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
      ∃ B : ℕ, ∀ a S p r, PureSeedExample c a S p r → min p r ≤ B :=
    fun h => fail (registered_pure_seed_examples.mpr h)
  push Not at unbounded
  obtain ⟨c,hc,hpow,large⟩ := unbounded
  choose a S p r w big using fun n : ℕ => large (2^n+1)
  have facts (n : ℕ) := pure_completion_data hc (w n)
  have grows : Tendsto a atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
    intro n
    have pd := (dvd_mul_right (p n) (r n)).trans (facts n).2.2.2.1
    have ple := Nat.le_of_dvd (by positivity : 0 < 2^(a n)+1) pd
    have low := min_le_left (p n) (r n)
    have high := big n
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0<2) hn.le
    omega
  have marks : Tendsto (fun n => min (p n) (r n)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
    intro n
    have small : n < 2^n := Nat.lt_two_pow_self
    have large := big n
    omega
  obtain ⟨L,φ,hφ,hs,hL⟩ := limiting_support_of_sequence (fun n => (facts n).1)
    (fun n => (facts n).2.2.1) grows
  exact ⟨c,a ∘ φ,S ∘ φ,p ∘ φ,r ∘ φ,L,hc,hpow,fun n => w (φ n),
    grows.comp hφ.tendsto_atTop,marks.comp hφ.tendsto_atTop,hs,hL⟩

theorem pure_finite_mersenne_constraints {c : ℕ} {a p r : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (hc : Odd c) (w : ∀ n, PureSeedExample c (a n) (S n) (p n) (r n))
    (grow : Tendsto (fun n => min (p n) (r n)) atTop atTop) (hs : SupportStabilizes S L)
    (hL : LimitingSupport c L) (hm : (mersenneSupport L).Finite) :
    ∃ (T : Finset ℕ) (φ : ℕ → ℕ), (T : Set ℕ) = unusedShiftPrimes c L ∧
      HasMultipleBinaryTails L ∧ StrictMono φ ∧
      (∀ B : ℕ, ∀ᶠ n in atTop, ∀ t ≤ B, t.Prime → t ≠ 2 → (t ∣ 1+p n ∨ t ∣ 1+r n) → t ∈ T) ∧
      (∀ K : ℕ, Odd K → (∃ᶠ n in atTop, K ∣ 2^(a n)+1) → K ∣ c*supportProd T) ∧
      (∀ d : ℕ, 0 < d → (∃ᶠ n in atTop, ∃ m : ℕ, Odd m ∧ a n=d*m) → 2^d+1 ∣ c*supportProd T) ∧
      ∀ i j : ℕ, i<j → Nat.gcd (2^(a (φ i))+1) (2^(a (φ j))+1) ∣ c*supportProd T := by
  classical
  have tails := finite_mersennes_force_multiple_chains hc.pos hL hm
  let hf := unusedShiftPrimes_finite_of_binary_tails (c := c) tails
  have facts (n : ℕ) := pure_completion_data hc (w n)
  have H (n : ℕ) := (facts n).1
  have mem (n : ℕ) : p n ∈ S n ∧ r n ∈ S n :=
    ⟨(facts n).2.2.2.2.1,(facts n).2.2.2.2.2.1⟩
  have pure (n : ℕ) := (facts n).2.2.2.2.2.2
  have recurs := fun K ho h => recurrent_odd_seed_dvd (K := K) H hs hL hf ho h
  have odd (n : ℕ) : Odd (2^(a n)+1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (facts n).2.1.ne'
    exact ⟨2^k,by rw [hk,pow_succ]; omega⟩
  obtain ⟨φ,hφ,gcd⟩ := gcd_subsequence_of_bounded_recurrence odd recurs
  refine ⟨hf.toFinset,φ,hf.coe_toFinset,tails,hφ,?_,recurs,
    fun _ hd h => recurrent_odd_multiple_dvd H hs hL hf hd h,gcd⟩
  intro B
  filter_upwards [small_pure_shift_divisors_eventually H hs mem pure grow B] with n hn
  exact fun t ht pt ho hd => hf.mem_toFinset.mpr (hn t ht pt ho hd)


/-- A fully bounded subcase of the registered pure pair statement. For
fixed core, exponent primes, 2-valuation cap and Mersenne member cap,
one bound works for every pair in every admissible completion. -/
theorem pure_seed_bound_with_smooth_exponents (c B K : ℕ) (P : Finset ℕ) (hc : Odd c) :
    ∃ U : ℕ, ∀ (a : ℕ) (S : Finset ℕ) (p r : ℕ), PureSeedExample c a S p r →
      a.primeFactors ⊆ P → a.factorization 2 ≤ B → (terminalSet S).card ≤ K → min p r ≤ U := by
  obtain ⟨A,bound⟩ := bounded_mersenne_count_bounds_smooth_exponents c B K P
  refine ⟨2^A+1,?_⟩
  intro a S p r w smooth two count
  have facts := pure_completion_data hc w
  have upper := bound a S facts.1 facts.2.2.1 smooth two count
  have pd := (dvd_mul_right p r).trans facts.2.2.2.1
  exact (min_le_left p r).trans ((Nat.le_of_dvd (by positivity : 0<2^a+1) pd).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) upper) 1))


theorem pure_seed_divisor_count {c a p r : ℕ} {S : Finset ℕ} (hc : Odd c)
    (w : PureSeedExample c a S p r) :
    (ordCompl[2] a).divisors.card + oddFactorCount (sigma c) ≤
      oddFactorCount c + (terminalSet S).card := by
  have H := pure_completion_data hc w
  exact divisor_count_mersenne_bound H.2.1 H.1 H.2.2.1

theorem pure_seed_effective_bound {c a p r B K P : ℕ} {S : Finset ℕ} (hc : Odd c)
    (w : PureSeedExample c a S p r) (hp : 1 ≤ P)
    (smooth : ∀ q ∈ a.primeFactors, q ≠ 2 → q ≤ P) (two : a.factorization 2 ≤ B)
    (count : (terminalSet S).card ≤ K) :
    min p r ≤ 2^(2^B*P^(oddFactorCount c+K-(1+oddFactorCount (sigma c))))+1 := by
  have h := pure_completion_data hc w
  have upper := effective_exponent_bound h.2.1 h.1 h.2.2.1 hp smooth two count
  have dvd := (dvd_mul_right p r).trans h.2.2.2.1
  exact (min_le_left p r).trans ((Nat.le_of_dvd (by positivity : 0<2^a+1) dvd).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) upper) 1))


/-- For 87360 the divisor-count bound including shift branching is sharp.
Its two terminal primes are 3 and 7. -/
theorem divisor_bound_sharp_87360 :
    let S : Finset ℕ := {3,5,7,13}
    let T := S.filter fun q => ordCompl[2] (1+q)=1
    T = {3,7} ∧ (ordCompl[2] 6).divisors.card = 2 ∧
      (ordCompl[2] 6).divisors.card + ArithmeticFunction.cardFactors (ordCompl[2] (sigma 1)) +
        (∑ q ∈ S, (ArithmeticFunction.cardFactors (ordCompl[2] (1+q))-1)) =
        T.card + ArithmeticFunction.cardFactors 1 := by
  decide +kernel

/-- Wall's example has three odd exponent divisors, one odd factor in
the core divisor sum and one excess shift factor. The two sides are 5 and 6. -/
theorem divisor_bound_wall :
    let S : Finset ℕ := {3,7,11,13,19,37,79,109,157,313}
    let T := S.filter fun q => ordCompl[2] (1+q)=1
    T = {3,7} ∧ (ordCompl[2] 18).divisors.card = 3 ∧
      (ordCompl[2] 18).divisors.card + ArithmeticFunction.cardFactors (ordCompl[2] (sigma 625)) +
        (∑ q ∈ S, (ArithmeticFunction.cardFactors (ordCompl[2] (1+q))-1)) = 5 ∧
      T.card + ArithmeticFunction.cardFactors 625 = 6 := by
  decide +kernel

end Erdos1052.ForcedCore
