import research.erdos1052.RayMultiplierWidth
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# The odd prime alphabet of a realizable multiplier ray

Every multiplier may be arbitrarily large. If an entire fixed ray has
arbitrarily long prefixes in the simple support, all odd prime factors of
all its multipliers, together with the forced repeated primes and one
ternary seed, must fit in the sum of the repeated support and leaf budgets.
-/

namespace Erdos1052.ForcedCore

theorem ray_seed_alphabet_missing_prefix {q B W : ℕ} {f m : ℕ → ℕ}
    (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i)
    (levels R : Finset ℕ) (factors : ∀ r ∈ R, r.Prime ∧ r≠2 ∧ ∃ i, r ∣ m i)
    (excess : ∀ d ∈ levels,
      B+W < ((({3,q} : Finset ℕ) ∪ R) ∪ (1+3^d).primeFactors.erase 2).card) :
    ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
      let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
      3 ∈ S → q ∈ S → (∃ d ∈ levels, n.factorization 3%(2*d)=d) →
      S.card≤B → (P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1).card≤W →
      ∃ j ≤ k, f j ∉ P := by
  classical
  have occurs : ∀ r ∈ R, ∃ i, r ∣ m i := fun r hr => (factors r hr).2.2
  choose! i hits using occurs
  let k := R.sup fun r => i r+1
  refine ⟨k,?_⟩
  intro n perfect S P h3 hq hlevel support width
  obtain ⟨d,hd,cong⟩ := hlevel
  by_contra! full
  let D := (({3,q} : Finset ℕ) ∪ R) ∪ (1+3^d).primeFactors.erase 2
  have budget := ray_seed_and_multiplier_budget (k:=k) perfect inc edge full D
  have h3prime := (Finset.mem_filter.mp h3).1
  have h3exp := (Finset.mem_filter.mp h3).2.2
  have outside : 3 ∉ P := fun mem => h3exp (Finset.mem_filter.mp mem).2.2
  have paid : D.card ≤ S.card+(P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1).card := by
    apply budget
    intro r hr
    rcases Finset.mem_union.mp hr with left | seed
    · rcases Finset.mem_union.mp left with fixed | fromMultiplier
      · have mem : r ∈ S := by
          rcases Finset.mem_insert.mp fixed with eq | one
          · exact eq ▸ h3
          · exact Finset.mem_singleton.mp one ▸ hq
        have info := Finset.mem_filter.mp mem
        exact ⟨Nat.prime_of_mem_primeFactors info.1,info.2.1,Or.inl mem⟩
      · have le := Finset.le_sup (f:=fun r => i r+1) fromMultiplier
        exact ⟨(factors r fromMultiplier).1,(factors r fromMultiplier).2.1,
          Or.inr (Or.inr ⟨i r,by change i r+1≤k at le; omega,hits r fromMultiplier⟩)⟩
    · have mem := Finset.mem_of_mem_erase seed
      have div : r ∣ 1+3^n.factorization 3 := (Nat.dvd_of_mem_primeFactors mem).trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul cong)
      exact ⟨Nat.prime_of_mem_primeFactors mem,Finset.ne_of_mem_erase seed,
        Or.inr (Or.inl ⟨3,h3prime,outside,div⟩)⟩
  exact (Nat.not_lt_of_ge (paid.trans (Nat.add_le_add support width))) (excess d hd)

/-- With budget B and terminal width W, even an unbounded multiplier sequence
has at most B+W distinct odd prime factors over its entire ray unless a fixed
prefix is excluded. The same budget includes the forced ternary seed. -/
theorem ray_finite_prime_alphabet {q B W : ℕ} {f m : ℕ → ℕ}
    (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i) (levels : Finset ℕ) :
    (∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
      let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
      3 ∈ S → q ∈ S → (∃ d ∈ levels, n.factorization 3%(2*d)=d) →
      S.card≤B → (P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1).card≤W →
      ∃ j ≤ k, f j ∉ P) ∨
    (∃ F : Finset ℕ, (∀ r, r ∈ F ↔ r.Prime ∧ r≠2 ∧ ∃ i, r ∣ m i) ∧
      ∃ d ∈ levels, ((({3,q} : Finset ℕ) ∪ F) ∪ (1+3^d).primeFactors.erase 2).card ≤ B+W) := by
  classical
  let seen : Set ℕ := {r | r.Prime ∧ r≠2 ∧ ∃ i, r ∣ m i}
  by_cases finite : seen.Finite
  · let F := finite.toFinset
    have exactSet (r : ℕ) : r ∈ F ↔ r.Prime ∧ r≠2 ∧ ∃ i, r ∣ m i := finite.mem_toFinset
    by_cases fit : ∃ d ∈ levels, ((({3,q} : Finset ℕ) ∪ F) ∪ (1+3^d).primeFactors.erase 2).card ≤ B+W
    · exact Or.inr ⟨F,exactSet,fit⟩
    · push Not at fit
      exact Or.inl (ray_seed_alphabet_missing_prefix inc edge levels F (fun r => (exactSet r).mp) fit)
  · have infinite : seen.Infinite := finite
    obtain ⟨F,sub,card⟩ := infinite.exists_subset_card_eq (B+W+1)
    apply Or.inl (ray_seed_alphabet_missing_prefix inc edge levels F (fun _ h => sub h) ?_)
    intro d _
    have lower : F ⊆ (({3,q} : Finset ℕ) ∪ F) ∪ (1+3^d).primeFactors.erase 2 :=
      (Finset.subset_union_right).trans Finset.subset_union_left
    have bound := Finset.card_le_card lower
    omega

end Erdos1052.ForcedCore
