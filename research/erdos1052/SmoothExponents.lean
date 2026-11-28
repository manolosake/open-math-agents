import research.erdos1052.RecurrentExponent
import Mathlib.Order.WellQuasiOrder

/-!
# Smooth exponents and Mersenne primes

A fixed-core sequence of unitary-perfect completions along an unbounded
chain of exponents with odd successive quotients would imply infinitely
many Mersenne primes. Dickson's lemma extracts such a chain if the prime
factors of the exponents lie in a fixed finite set and their valuations at
2 are bounded. S. W. Graham proved the complete classification for the
special core 1 in "Unitary perfect numbers with squarefree odd part"
(1989), https://www.fq.math.ca/Scanned/27-5/graham.pdf.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

def mersennePrimes : Set ℕ := {q | q.Prime ∧ ∃ k : ℕ, 1+q=2^k}

theorem odd_multiple_chain_limit_mersennes {c : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ho : ∀ n q, q ∈ S n → q ≠ 2)
    (grow : Tendsto a atTop atTop)
    (nested : ∀ i j : ℕ, i ≤ j → ∃ m : ℕ, Odd m ∧ a j=a i*m) :
    ∃ (L : Set ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ SupportStabilizes (S ∘ φ) L ∧
      LimitingSupport c L ∧ (mersenneSupport L).Infinite := by
  obtain ⟨L,φ,hφ,hs,hL⟩ := limiting_support_of_sequence H ho grow
  refine ⟨L,φ,hφ,hs,hL,?_⟩
  intro hm
  obtain ⟨M,_,_,bound⟩ := finite_mersennes_bound_recurrent_exponents (a := a ∘ φ)
    (fun n => H (φ n)) hs hL hm
  obtain ⟨i,hi⟩ := (grow.eventually (eventually_gt_atTop M)).exists
  have recurring : ∀ᶠ n in atTop, ∃ m : ℕ, Odd m ∧ (a ∘ φ) n=a i*m :=
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop i)).mono fun n hn => nested i (φ n) hn
  have upper := bound (a i) (by omega) recurring.frequently
  have lower : a i < 2^(a i) := Nat.lt_two_pow_self
  omega

theorem infinite_mersennes_of_odd_multiple_chain {c : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ho : ∀ n q, q ∈ S n → q ≠ 2)
    (grow : Tendsto a atTop atTop)
    (nested : ∀ i j : ℕ, i ≤ j → ∃ m : ℕ, Odd m ∧ a j=a i*m) :
    mersennePrimes.Infinite := by
  obtain ⟨L,_,_,_,hL,inf⟩ := odd_multiple_chain_limit_mersennes H ho grow nested
  exact inf.mono fun q hq => ⟨(hL.primes q hq.1).1,hq.2⟩

theorem infinite_mersennes_of_geometric_exponents {c b d : ℕ} {S : ℕ → Finset ℕ}
    (hb : 1<b) (odd : Odd b) (hd : 0<d) (H : ∀ n, Completion (d*b^n) c (S n))
    (ho : ∀ n q, q ∈ S n → q ≠ 2) : mersennePrimes.Infinite := by
  apply infinite_mersennes_of_odd_multiple_chain H ho
  · apply tendsto_atTop_mono (f := fun n : ℕ => b^n) _ (tendsto_pow_atTop_atTop_of_one_lt hb)
    intro n
    exact Nat.le_mul_of_pos_left _ hd
  · intro i j hij
    refine ⟨b^(j-i),odd.pow,?_⟩
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hij]

private theorem odd_quotient_of_equal_two_valuations {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (div : x ∣ y) (val : x.factorization 2 = y.factorization 2) :
    ∃ m : ℕ, Odd m ∧ y=x*m := by
  obtain ⟨m,rfl⟩ := div
  have pos : 0 < m := Nat.pos_of_mul_pos_left hy
  rw [Nat.factorization_mul hx.ne' pos.ne',Finsupp.add_apply] at val
  refine ⟨m,?_,rfl⟩
  apply Nat.not_even_iff_odd.mp
  intro even
  have := Nat.prime_two.factorization_pos_of_dvd pos.ne' (even_iff_two_dvd.mp even)
  omega

theorem smooth_exponents_have_odd_multiple_subsequence {a : ℕ → ℕ} {B : ℕ} {P : Finset ℕ}
    (pos : ∀ n, 0<a n) (smooth : ∀ n, (a n).primeFactors ⊆ P)
    (two : ∀ n, (a n).factorization 2 ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j : ℕ, i ≤ j →
      ∃ m : ℕ, Odd m ∧ a (φ j) = a (φ i)*m := by
  classical
  have someVal : ∃ᶠ n in atTop, ∃ h ∈ Finset.range (B+1), (a n).factorization 2 = h :=
    (Eventually.of_forall fun n => ⟨_,Finset.mem_range.mpr (by have := two n; omega),rfl⟩).frequently
  obtain ⟨h,_,often⟩ := (frequently_exists_finset _).mp someVal
  obtain ⟨ψ,hψ,same⟩ := extraction_of_frequently_atTop often
  let v (n : ℕ) (q : ↥P) := (a (ψ n)).factorization q.val
  obtain ⟨g,mon⟩ := wellQuasiOrdered_le.exists_monotone_subseq v
  refine ⟨ψ ∘ g,hψ.comp g.strictMono,?_⟩
  intro i j hij
  apply odd_quotient_of_equal_two_valuations (pos _) (pos _) _ ((same (g i)).trans (same (g j)).symm)
  apply (Nat.factorization_le_iff_dvd (pos _).ne' (pos _).ne').mp
  intro q
  by_cases hq : q ∈ P
  · exact mon i j hij ⟨q,hq⟩
  · have absent : q ∉ (a (ψ (g i))).primeFactors := fun hp => hq (smooth _ hp)
    have hz : (a (ψ (g i))).factorization q = 0 := Finsupp.notMem_support_iff.mp absent
    change (a (ψ (g i))).factorization q ≤ _
    rw [hz]
    exact Nat.zero_le _

theorem infinite_mersennes_of_smooth_exponents {c B : ℕ} {P : Finset ℕ} {a : ℕ → ℕ}
    {S : ℕ → Finset ℕ} (H : ∀ n, Completion (a n) c (S n))
    (ho : ∀ n q, q ∈ S n → q ≠ 2) (grow : Tendsto a atTop atTop)
    (pos : ∀ n, 0<a n) (smooth : ∀ n, (a n).primeFactors ⊆ P)
    (two : ∀ n, (a n).factorization 2 ≤ B) : mersennePrimes.Infinite := by
  obtain ⟨φ,hφ,nested⟩ := smooth_exponents_have_odd_multiple_subsequence pos smooth two
  exact infinite_mersennes_of_odd_multiple_chain (a := a ∘ φ) (S := S ∘ φ)
    (fun n => H (φ n)) (fun n => ho (φ n)) (grow.comp hφ.tendsto_atTop) nested

theorem finite_mersennes_bound_smooth_exponents (finite : mersennePrimes.Finite)
    (c B : ℕ) (P : Finset ℕ) :
    ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), Completion a c S → (∀ q ∈ S, q ≠ 2) →
      a.primeFactors ⊆ P → a.factorization 2 ≤ B → a ≤ A := by
  classical
  by_contra unbounded
  push Not at unbounded
  choose a S H ho smooth two big using unbounded
  have grow : Tendsto a atTop atTop := tendsto_atTop_mono (fun n => (big n).le) tendsto_id
  have pos (n : ℕ) : 0<a n := Nat.zero_lt_succ n |>.trans_le (big n)
  exact infinite_mersennes_of_smooth_exponents H ho grow pos smooth two finite


theorem bounded_mersenne_members_stable {S : ℕ → Finset ℕ} {L : Set ℕ} {K : ℕ}
    (hs : SupportStabilizes S L) (count : ∀ n, (terminalSet (S n)).card ≤ K) :
    (mersenneSupport L).Finite := by
  classical
  by_contra inf
  obtain ⟨D,sub,card⟩ := Set.Infinite.exists_subset_card_eq inf (K+1)
  have toL : (D : Set ℕ) ⊆ L := fun q hq => (sub hq).1
  obtain ⟨n,hD⟩ := (stable_finite_subset hs toL).exists
  have sm : D ⊆ terminalSet (S n) := fun q hq =>
    Finset.mem_filter.mpr ⟨hD hq,(sub hq).2⟩
  have := (Finset.card_le_card sm).trans (count n)
  omega

/-- An unconditional uniform bound. The hypothesis caps Mersenne primes
in each individual completion, even when infinitely many exist globally. -/
theorem bounded_mersenne_count_bounds_smooth_exponents (c B K : ℕ) (P : Finset ℕ) :
    ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), Completion a c S → (∀ q ∈ S, q ≠ 2) →
      a.primeFactors ⊆ P → a.factorization 2 ≤ B → (terminalSet S).card ≤ K → a ≤ A := by
  classical
  by_contra unbounded
  push Not at unbounded
  choose a S H ho smooth two count big using unbounded
  have grow : Tendsto a atTop atTop := tendsto_atTop_mono (fun n => (big n).le) tendsto_id
  have pos (n : ℕ) : 0<a n := Nat.zero_lt_succ n |>.trans_le (big n)
  obtain ⟨φ,hφ,nested⟩ := smooth_exponents_have_odd_multiple_subsequence pos smooth two
  obtain ⟨L,ψ,_,stable,_,inf⟩ := odd_multiple_chain_limit_mersennes
    (a := a ∘ φ) (S := S ∘ φ) (fun n => H (φ n)) (fun n => ho (φ n))
    (grow.comp hφ.tendsto_atTop) nested
  exact inf (bounded_mersenne_members_stable stable (fun n => count (φ (ψ n))))


theorem unbounded_exponents_force_three_alternatives {c : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ho : ∀ n q, q ∈ S n → q ≠ 2)
    (grow : Tendsto a atTop atTop) (B : ℕ) :
    ∀ᶠ n in atTop, B < (a n).factorization 2 ∨ (∃ q ∈ (a n).primeFactors, B < q) ∨
      B < (terminalSet (S n)).card := by
  obtain ⟨A,hA⟩ := bounded_mersenne_count_bounds_smooth_exponents c B B (Finset.range (B+1))
  filter_upwards [grow.eventually (eventually_gt_atTop A)] with n hn
  by_contra none
  push Not at none
  obtain ⟨two,small,count⟩ := none
  have smooth : (a n).primeFactors ⊆ Finset.range (B+1) := fun q hq =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (small q hq))
  exact hn.not_ge (hA (a n) (S n) (H n) (ho n) smooth two count)

theorem smooth_exponents_force_shared_mersennes {c B : ℕ} {P : Finset ℕ} {a : ℕ → ℕ}
    {S : ℕ → Finset ℕ} (H : ∀ n, Completion (a n) c (S n))
    (ho : ∀ n q, q ∈ S n → q ≠ 2) (grow : Tendsto a atTop atTop)
    (pos : ∀ n, 0<a n) (smooth : ∀ n, (a n).primeFactors ⊆ P)
    (two : ∀ n, (a n).factorization 2 ≤ B) :
    ∃ η : ℕ → ℕ, StrictMono η ∧ ∀ K : ℕ, ∃ D : Finset ℕ, D.card=K ∧
      (D : Set ℕ) ⊆ mersennePrimes ∧ ∀ᶠ n in atTop, D ⊆ S (η n) := by
  obtain ⟨φ,hφ,nested⟩ := smooth_exponents_have_odd_multiple_subsequence pos smooth two
  obtain ⟨L,ψ,hψ,stable,hL,inf⟩ := odd_multiple_chain_limit_mersennes
    (a := a ∘ φ) (S := S ∘ φ) (fun n => H (φ n)) (fun n => ho (φ n))
    (grow.comp hφ.tendsto_atTop) nested
  refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
  intro K
  obtain ⟨D,sub,card⟩ := inf.exists_subset_card_eq K
  have toL : (D : Set ℕ) ⊆ L := fun _ hq => (sub hq).1
  exact ⟨D,card,fun q hq => ⟨(hL.primes q (toL hq)).1,(sub hq).2⟩,
    stable_finite_subset stable toL⟩

end Erdos1052.ForcedCore
