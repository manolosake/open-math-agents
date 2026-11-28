import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
import Mathlib

/-!
# The cost of distinct Mersenne exponents in the unitary-perfect shift forest

The square-root bound in @RickyDash's Left to Solve note #197038 uses that
the Mersenne leaf exponents are distinct primes. Splitting those exponents
at a power of two and using the elementary primorial bound gives a logarithmic
saving for every balanced tuple. The conservation identity is @Progren’s
`omega_conservation` in https://github.com/lefttosolve2/open-math-agents/pull/33787.
The primorial bound is Mathlib's `primorial_le_four_pow`.

If X is the branching excess plus the two source multiplicities, less Ω(c),
the main estimate is X² ⌊(⌊log₂ X⌋ − 2)/8⌋ ≤ 2(a + 1), using natural subtraction.
In particular, for fixed c, branching excess is o(√a) uniformly over balanced S.
-/

namespace Erdos1052.ShiftPrimeBudget

open Finset
open scoped BigOperators Classical

/-- At most π(x) of the distinct exponents are at most x. -/
theorem prime_set_tail_cost (E : Finset ℕ) (hp : ∀ e ∈ E, e.Prime) (x : ℕ) :
    (E.card - Nat.primeCounting x) * x ≤ ∑ e ∈ E, e := by
  let small := E.filter (fun e => e ≤ x)
  let large := E.filter (fun e => ¬ e ≤ x)
  have hs : small.card ≤ Nat.primeCounting x := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro e he
    obtain ⟨hE, hx⟩ := Finset.mem_filter.mp he
    exact Nat.mem_primesLE.mpr ⟨hx, hp e hE⟩
  have part : small.card + large.card = E.card := E.card_filter_add_card_filter_not _
  calc
    _ ≤ large.card * x := Nat.mul_le_mul_right _ (by omega)
    _ = ∑ _ ∈ large, x := by simp
    _ ≤ ∑ e ∈ large, e := Finset.sum_le_sum fun e he => (lt_of_not_ge (Finset.mem_filter.mp he).2).le
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Every prime in this range contributes at least h bits to the primorial up to x. -/
theorem high_prime_count (x h : ℕ) :
    h * ((Nat.primesLE x).filter (fun p => 2 ^ h ≤ p)).card ≤ 2 * x := by
  let L := (Nat.primesLE x).filter (fun p => 2 ^ h ≤ p)
  have sub : L ⊆ Nat.primesLE x := Finset.filter_subset _ _
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (h * L.card) = ∏ _ ∈ L, (2 ^ h : ℕ) := by simp [pow_mul]
    _ ≤ ∏ p ∈ L, p := Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2)
    _ ≤ primorial x := Nat.le_of_dvd (primorial_pos x) (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    _ ≤ 4 ^ x := primorial_le_four_pow x
    _ = 2 ^ (2 * x) := by rw [pow_mul]; norm_num

/-- A threshold-free bound on the sum of k distinct primes using the binary logarithm. -/
theorem prime_set_explicit_cost (E : Finset ℕ) (primes : ∀ e ∈ E, e.Prime) :
    E.card ^ 2 * ((Nat.log 2 E.card - 2) / 8) ≤ 2 * ∑ e ∈ E, e := by
  let k := E.card
  let h := Nat.log 2 k - 2
  let t := h / 8
  let x := t * k
  change k ^ 2 * t ≤ _
  rcases eq_or_ne t 0 with ht | ht
  · simp [ht]
  have hlog : 2 ≤ Nat.log 2 k := by dsimp [t,h] at ht; omega
  have hn : k ≠ 0 := by intro hz; simp [hz] at hlog
  let low := (Nat.primesLE x).filter (fun p => p < 2 ^ h)
  let high := (Nat.primesLE x).filter (fun p => 2 ^ h ≤ p)
  have small : low.card ≤ 2 ^ h := by
    have sub : low ⊆ Finset.range (2 ^ h) := fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card sub
  have fourLow : 4 * low.card ≤ k := by
    calc
      _ ≤ 4 * (2 ^ h) := Nat.mul_le_mul_left _ small
      _ = 2 ^ (h + 2) := by rw [pow_add]; ring
      _ = 2 ^ Nat.log 2 k := by rw [show h + 2 = Nat.log 2 k by dsimp [h]; omega]
      _ ≤ k := Nat.pow_log_le_self 2 hn
  have big : h * high.card ≤ 2 * x := high_prime_count x h
  have fourHigh : 4 * high.card ≤ k := by
    apply le_of_mul_le_mul_left (a := 2 * t) _ (by omega : 0 < 2 * t)
    calc
      (2 * t) * (4 * high.card) = (8 * t) * high.card := by ring
      _ ≤ h * high.card := Nat.mul_le_mul_right _ (by dsimp [t]; omega)
      _ ≤ 2 * x := big
      _ = (2 * t) * k := by dsimp [x]; ring
  have part : low.card + high.card = Nat.primeCounting x := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    simpa [low, high, not_lt] using (Nat.primesLE x).card_filter_add_card_filter_not (fun p => p < 2 ^ h)
  have tail : k ≤ 2 * (k - Nat.primeCounting x) := by omega
  calc
    _ = k * (t * k) := by ring
    _ ≤ (2 * (k - Nat.primeCounting x)) * (t * k) := Nat.mul_le_mul_right _ tail
    _ = 2 * ((k - Nat.primeCounting x) * x) := by dsimp [x]; ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (prime_set_tail_cost E primes x)

/-- The same estimate absorbs any fixed multiple of k² as soon as k is sufficiently large. -/
theorem prime_set_quadratic_cost (t : ℕ) (E : Finset ℕ) (primes : ∀ e ∈ E, e.Prime)
    (large : 2 ^ (16 * t + 2) ≤ E.card) : t * E.card ^ 2 ≤ ∑ e ∈ E, e := by
  have enough : 16 * t + 2 ≤ Nat.log 2 E.card := Nat.le_log_of_pow_le (by decide) large
  have step : 2 * t ≤ (Nat.log 2 E.card - 2) / 8 := by omega
  have upper := prime_set_explicit_cost E primes
  have lower := Nat.mul_le_mul_left (E.card ^ 2) step
  nlinarith only [lower, upper]

open ArithmeticFunction

/-- The vertices whose shifted value has no odd part. -/
def mersenneLeaves (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => ordCompl[2] (1 + p) = 1)

/-- The registered branching excess, with zero contribution from vertices with no children. -/
def branchExcess (S : Finset ℕ) : ℕ :=
  ∑ p ∈ S, ((S.filter (fun r => r ∣ 1 + p)).card - 1)

private theorem odd_prime_not_divided_by_two {q : ℕ} (hq : q.Prime) (hne : q ≠ 2) :
    ¬ 2 ∣ q := fun h => hne ((hq.dvd_iff_eq (by decide : 2 ≠ 1)).mp h)

/-- Each leaf spends its distinct prime exponent out of a budget of a + 1 powers of two. -/
theorem mersenne_exponents (a c u : ℕ) (S : Finset ℕ) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hbal : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    ∃ E : Finset ℕ, E.card = (mersenneLeaves S).card ∧
      (∀ e ∈ E, e.Prime) ∧ (∑ e ∈ E, e) ≤ a + 1 := by
  let M := mersenneLeaves S
  let v := fun p : ℕ => (1 + p).factorization 2
  have sub : M ⊆ S := Finset.filter_subset _ _
  have repr (q : ℕ) (hq : q ∈ M) : 2 ^ v q = 1 + q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [(Finset.mem_filter.mp hq).2, mul_one] at h
    exact h
  have inj : Set.InjOn v M := by
    intro p hp q hq eq
    have same := congrArg (fun e : ℕ => 2 ^ e) eq
    change 2 ^ v p = 2 ^ v q at same
    rw [repr p hp, repr q hq] at same
    omega
  refine ⟨M.image v, Finset.card_image_of_injOn inj, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hm, rfl⟩ := Finset.mem_image.mp he
    apply Nat.Prime.of_mersenne
    change (2 ^ v p - 1).Prime
    simpa [repr p hm] using (hp p (sub hm)).1
  · let O := c * (∏ p ∈ S, p)
    have cop : Nat.Coprime 2 O := by
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro hd
      rcases Nat.prime_two.dvd_mul.mp hd with hc2 | hs2
      · obtain ⟨j, hj⟩ := hc
        omega
      · obtain ⟨q, hq, d⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hs2
        exact odd_prime_not_divided_by_two (hp q hq).1 (hp q hq).2 d
    rw [Finset.sum_image inj]
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    apply (cop.pow_left _).dvd_of_dvd_mul_right
    calc
      2 ^ (∑ e ∈ M, v e) = ∏ p ∈ M, (1 + p) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl repr
      _ ∣ ∏ p ∈ S, (1 + p) := Finset.prod_dvd_prod_of_subset M S _ sub
      _ ∣ u * (∏ p ∈ S, (1 + p)) := dvd_mul_left _ _
      _ = 2 ^ (a + 1) * O := by rw [hbal, pow_succ]; dsimp [O]; ring

/-- The excess and both sources of odd factors are jointly bounded by the leaves and core.
The identity on total prime multiplicities is @Progren's merged omega_conservation. -/
theorem excess_and_seed_cost (a c : ℕ) (S : Finset ℕ) (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    branchExcess S + cardFactors (2 ^ a + 1) +
      cardFactors (ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) ≤
      (mersenneLeaves S).card + cardFactors c := by
  have bound (p : ℕ) : (S.filter (fun r => r ∣ 1 + p)).card ≤ cardFactors (ordCompl[2] (1 + p)) := by
    let v := ordCompl[2] (1 + p)
    have sub : S.filter (fun r => r ∣ 1 + p) ⊆ v.primeFactors := by
      intro r hr
      obtain ⟨hrS, hdiv⟩ := Finset.mem_filter.mp hr
      have hrp := hp r hrS
      exact Nat.mem_primeFactors.mpr ⟨hrp.1, Nat.dvd_ordCompl_of_dvd_not_dvd hdiv
        (odd_prime_not_divided_by_two hrp.1 hrp.2), (Nat.ordCompl_pos 2 (by omega)).ne'⟩
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le (l := v.primeFactorsList))
  have hsum : branchExcess S ≤ ∑ p ∈ S, (cardFactors (ordCompl[2] (1 + p)) - 1) :=
    Finset.sum_le_sum (fun p _ => Nat.sub_le_sub_right (bound p) 1)
  have h := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.omega_conservation ha hc hp hbal
  unfold mersenneLeaves
  omega

/-- For every balanced tuple, the net branching and source cost X satisfies an explicit
logarithmic bound valid at all sizes. -/
theorem branching_log_cost (a c : ℕ) (S : Finset ℕ) (ha : 0 < a) (hc : Odd c)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (balance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    let X := branchExcess S + cardFactors (2 ^ a + 1) +
      cardFactors (ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) - cardFactors c
    X ^ 2 * ((Nat.log 2 X - 2) / 8) ≤ 2 * (a + 1) := by
  intro X
  have two : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h => ⟨(hs p h).1, fun e => (hs p h).2 (e ▸ two)⟩
  obtain ⟨E, size, primes, budget⟩ := mersenne_exponents a c _ S hc hp balance
  have upper := excess_and_seed_cost a c S ha hc hp balance
  have hXE : X ≤ E.card := by dsimp [X]; omega
  calc
    _ ≤ E.card ^ 2 * ((Nat.log 2 E.card - 2) / 8) := Nat.mul_le_mul
      (Nat.pow_le_pow_left hXE 2) (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.log_mono_right hXE) 2))
    _ ≤ 2 * ∑ e ∈ E, e := prime_set_explicit_cost E primes
    _ ≤ _ := Nat.mul_le_mul_left 2 budget

/-- Every fixed multiple of the squared excess above the fixed core eventually fits in a + 1.
The threshold is explicit and uniform over balanced sets S. -/
theorem branching_subsqrt (t a c : ℕ) (S : Finset ℕ) (ha : 0 < a) (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (balance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    let X := branchExcess S + cardFactors (2 ^ a + 1) +
      cardFactors (ordCompl[2] (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) - cardFactors c
    X < 2 ^ (16 * t + 2) ∨ t * X ^ 2 ≤ a + 1 := by
  intro X
  obtain ⟨E, size, primes, budget⟩ := mersenne_exponents a c _ S hc hp balance
  have upper := excess_and_seed_cost a c S ha hc hp balance
  have hXE : X ≤ E.card := by dsimp [X]; omega
  by_cases h : X < 2 ^ (16 * t + 2)
  · exact Or.inl h
  · have long : 2 ^ (16 * t + 2) ≤ E.card := by omega
    exact Or.inr <| (Nat.mul_le_mul_left t (Nat.pow_le_pow_left hXE 2)).trans
      ((prime_set_quadratic_cost t E primes long).trans budget)

end Erdos1052.ShiftPrimeBudget
