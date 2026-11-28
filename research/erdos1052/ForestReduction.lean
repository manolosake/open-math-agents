import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Two escaping simple seed primes and the shape of their limiting support

The first step extracts a limiting support at one fixed core and classifies
its possible shapes. Its Euler product equals the rational number 2c/σ*(c).
If the support has finitely many Mersenne members, outside a finite set it
is a union of at least two disjoint infinite chains of odd primes with
q(n+1)+1=2^e(n)q(n). The product on a single such chain is irrational.

The second and third steps concern only sequences of actual admissible
balances. They ask whether both marked seed primes can escape along each
of the two kinds of limiting support. Neither step asserts irrationality
for arbitrary collections of unrelated primes.

Credit: @manolosake. The registered pair bound is due to @eltociear.
The factored unitary balance is due to @Progren. The finite forcing work
builds on @edzhuang, the forest discussion included @sobrien032, and the
finite prime-chain method is due to S. W. Graham (1989).
-/

namespace Erdos1052.LimitingForestCases

open Filter Topology Classical

def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ), Odd c →
    (∀ n, 0 < a n ∧ (∀ q ∈ S n, q.Prime ∧ ¬q ∣ 2^(a n)*c) ∧
      σ (2^(a n)*c)*(∏ q ∈ S n, (1+q)) = (2*(2^(a n)*c))*(∏ q ∈ S n, q)) →
    Tendsto a atTop atTop →
    ∃ (L : Set ℕ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ q, ∀ᶠ n in atTop, q ∈ S (φ n) ↔ q ∈ L) ∧ L.Infinite ∧
      Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) ∧
      ({q ∈ L | ∃ k : ℕ, 1+q=2^k}.Infinite ∨
       ∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n))

def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    ({q ∈ L | ∃ k : ℕ, 1+q=2^k}.Infinite) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

def H3 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1 := by
  intro compact mersenne chains
  classical
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  let good (c a : ℕ) (S : Finset ℕ) (p r : ℕ) : Prop :=
    let b := 2^a*c
    let u := σ b
    5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) ∧
      p ∈ S ∧ r ∈ S ∧ p ≠ r ∧ p*r ∣ 2^a+1
  by_contra failBound
  have witnesses : ∃ c : ℕ, Odd c ∧ (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) ∧
      ∀ B : ℕ, ∃ a S p r, good c a S p r ∧ B < min p r := by
    by_contra none
    apply failBound
    intro c hc hpow
    by_contra nobound
    apply none
    refine ⟨c,hc,hpow,?_⟩
    intro B
    by_contra noSeq
    apply nobound
    refine ⟨B,?_⟩
    intro a S b u ha hs hsub hq hbal p r hp hr pair ps rs ne
    by_contra! hmin
    exact noSeq ⟨a,S,p,r,⟨ha,hs,hsub,hq,hbal,ps,rs,ne,pair⟩,hmin⟩
  obtain ⟨c,hc,hpow,h⟩ := witnesses
  choose a S p r goodAt grows using fun n : ℕ => h (2^n+1)
  have exponents (n : ℕ) : n < a n := by
    obtain ⟨_,_,_,_,_,_,_,_,pair⟩ := goodAt n
    have pd := (dvd_mul_right (p n) (r n)).trans pair
    have ple := Nat.le_of_dvd (by positivity : 0 < 2^(a n)+1) pd
    have hmin := grows n
    have hlo := min_le_left (p n) (r n)
    by_contra! hn
    have hpow' := Nat.pow_le_pow_right (by decide : 0<2) hn
    omega
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono (fun n => (exponents n).le) tendsto_id
  have hroots : Tendsto (fun n => min (p n) (r n)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
    intro n
    have hp : n < 2^n := Nat.lt_two_pow_self
    have hg := grows n
    omega
  obtain ⟨L,φ,hφ,stable,_,value,shape⟩ := compact c a S hc (fun n => by
    obtain ⟨ha,_,_,hp,hb,_⟩ := goodAt n
    exact ⟨by omega,hp,hb⟩) ha
  have diverge : Tendsto (fun n => min ((p ∘ φ) n) ((r ∘ φ) n)) atTop atTop :=
    hroots.comp hφ.tendsto_atTop
  rcases shape with many | rays
  · exact mersenne c (a ∘ φ) (S ∘ φ) (p ∘ φ) (r ∘ φ) L hc hpow
      (fun n => goodAt (φ n)) stable value many diverge
  · exact chains c (a ∘ φ) (S ∘ φ) (p ∘ φ) (r ∘ φ) L hc hpow
      (fun n => goodAt (φ n)) stable value rays diverge

end Erdos1052.LimitingForestCases
