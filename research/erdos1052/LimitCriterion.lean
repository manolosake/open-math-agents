import research.erdos1052.CompactAbundancy
import research.erdos1052.SeedRankCriterion

/-!
# Infinite-support obstruction for unbounded exponents

Failure of the registered two-seed bound produces an infinite set of odd
primes at one fixed odd powerful core. Its finite subsets obey the valuation
budgets and strict unitary inequalities, while its Euler product has the
exact rational limit 2c/σ*(c).
-/

namespace Erdos1052.ForcedCore

open Filter Topology

open Classical in
structure LimitingSupport (c : ℕ) (L : Set ℕ) : Prop where
  infinite : L.Infinite
  primes : ∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c
  deficient : ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → sigma c*shifts D < 2*c*supportProd D
  forced : ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p ∣ c →
    p ∣ sigma c*shifts D → p ∈ L
  capacity : ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p ≠ 2 →
    (sigma c*shifts D).factorization p ≤ c.factorization p + if p ∈ L then 1 else 0
  product : Tendsto (fun K => realAbundancy (supportPrefix L K)) atTop (𝓝 (coreLimit c))

theorem limiting_support_of_sequence {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (ho : ∀ n q, q ∈ S n → q ≠ 2)
    (ha : Tendsto a atTop atTop) :
    ∃ (L : Set ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ SupportStabilizes (S ∘ φ) L ∧
      LimitingSupport c L := by
  classical
  obtain ⟨L,φ,hφ,h⟩ := exists_stable_subsequence S
  have H' (n : ℕ) : Completion ((a ∘ φ) n) c ((S ∘ φ) n) := H (φ n)
  have ho' (n q : ℕ) (h : q ∈ (S ∘ φ) n) : q ≠ 2 := ho (φ n) q h
  have ha' := ha.comp hφ.tendsto_atTop
  refine ⟨L,φ,hφ,h,stable_limit_infinite H' ho' ha' h,?_,?_,?_,?_,
    stable_prefix_product_tendsto H' ho' ha' h⟩
  · intro p hp
    obtain ⟨n,hn⟩ := (h p).exists
    have hm := hn.mpr hp
    exact ⟨((H' n).primes p hm).1,ho' n p hm,((H' n).primes p hm).2⟩
  · exact fun _ hD => stable_strict_ratio H' h hD
  · exact fun _ hD _ hp ho hc hd => stable_forced_prime H' h hD hp ho hc hd
  · exact fun _ hD _ ho => stable_odd_capacity H' h hD ho

def boundedCoreExponents (c : ℕ) : Prop :=
  ∃ B : ℕ, ∀ {a : ℕ} {S : Finset ℕ}, Completion a c S → (∀ q ∈ S, q ≠ 2) → a ≤ B

theorem limiting_support_of_unbounded_exponents {c : ℕ} (hu : ¬ boundedCoreExponents c) :
    ∃ L : Set ℕ, LimitingSupport c L := by
  classical
  have ex (n : ℕ) : ∃ (a : ℕ) (S : Finset ℕ), n < a ∧ Completion a c S ∧ (∀ q ∈ S, q ≠ 2) := by
    by_contra hn
    apply hu
    refine ⟨n,?_⟩
    intro a S H ho
    by_contra! ha
    exact hn ⟨a,S,ha,H,ho⟩
  choose a S ha H ho using ex
  have ht : Tendsto a atTop atTop := tendsto_atTop_mono (fun n => (ha n).le) tendsto_id
  obtain ⟨L,_,_,_,hL⟩ := limiting_support_of_sequence H ho ht
  exact ⟨L,hL⟩

theorem registered_pair_of_bounded_exponents
    (hb : ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → boundedCoreExponents c) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1 := by
  intro c hc hpow
  obtain ⟨A,hA⟩ := hb c hc hpow
  refine ⟨2^A+1,?_⟩
  intro a S b u ha hcard hsub hS he p r pp rp hpr hps hrs hne
  have H := completion_of_balance (by omega : 0<a) hc hS he
  have ho (q : ℕ) (hq : q ∈ S) : q ≠ 2 := by
    have low := (Finset.mem_Icc.mp (hsub hq)).1
    omega
  have hbound := hA H ho
  have pd : p ∣ 2^a+1 := (dvd_mul_right p r).trans hpr
  have ple := Nat.le_of_dvd (by positivity : 0 < 2^a+1) pd
  exact (min_le_left _ _).trans (ple.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hbound) 1))

theorem limit_obstruction_of_registered_failure
    (hf : ¬OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1) :
    ∃ c : ℕ, Odd c ∧ (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) ∧
      ∃ L : Set ℕ, LimitingSupport c L := by
  classical
  by_contra hex
  apply hf
  apply registered_pair_of_bounded_exponents
  intro c hc hp
  by_contra hb
  exact hex ⟨c,hc,hp,limiting_support_of_unbounded_exponents hb⟩

end Erdos1052.ForcedCore
