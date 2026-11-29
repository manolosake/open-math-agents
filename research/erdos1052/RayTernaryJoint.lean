import research.erdos1052.RayTernaryCofactor

/-!
# One ternary seed level satisfying both support constraints at every depth

The same seed exponent class must accommodate the odd radical of the
cofactor and all its squared odd primes. This permits a finite certificate
even when different levels first exceed different bounds at different depths.
-/

namespace Erdos1052.ForcedCore

theorem ray_ternary_joint_budget {q B W : ℕ} {f m : ℕ → ℕ}
    (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i) (levels : Finset ℕ) :
    let C (d k : ℕ) := (1+3^d)*(∏ i ∈ Finset.range k, m i)
    (∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
      let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
      3 ∈ S → q ∈ S → (∃ d ∈ levels, n.factorization 3%(2*d)=d) →
      S.card≤B → (P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1).card≤W →
      ∃ j ≤ k, f j ∉ P) ∨
    (∃ d ∈ levels, ∀ k : ℕ,
      let A := (C d k).primeFactors.erase 2
      (({3,q} : Finset ℕ) ∪ A).card ≤ B+W ∧
      (({3,q} : Finset ℕ) ∪ (A.filter fun r => r^2 ∣ C d k)).card ≤ B) := by
  classical
  intro C
  let fits (d k : ℕ) : Prop :=
    let A := (C d k).primeFactors.erase 2
    (({3,q} : Finset ℕ) ∪ A).card ≤ B+W ∧
    (({3,q} : Finset ℕ) ∪ (A.filter fun r => r^2 ∣ C d k)).card ≤ B
  by_cases possible : ∃ d ∈ levels, ∀ k, fits d k
  · exact Or.inr possible
  have someBad : ∀ d ∈ levels, ∃ k, ¬fits d k := by
    intro d hd
    by_contra! allFit
    exact possible ⟨d,hd,allFit⟩
  choose! index bad using someBad
  refine Or.inl ⟨levels.sup index,?_⟩
  intro n perfect S P h3 hq level support width
  obtain ⟨d,hd,cong⟩ := level
  by_contra! embedded
  let k := index d
  have full (j : ℕ) (hj : j≤k) : f j ∈ P :=
    embedded j (hj.trans (Finset.le_sup (f:=index) hd))
  apply bad d hd
  let A := (C d k).primeFactors.erase 2
  have h3info := Finset.mem_filter.mp h3
  have seed : 1+3^d ∣ 1+3^n.factorization 3 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul cong
  have seeds (r : ℕ) (hr : r ∈ ({3,q} : Finset ℕ)) : r ∈ S := by
    rcases Finset.mem_insert.mp hr with rfl | singleton
    · exact h3
    · exact Finset.mem_singleton.mp singleton ▸ hq
  constructor
  · apply (ray_seed_and_multiplier_budget perfect inc edge full (({3,q} : Finset ℕ) ∪ A) ?_).trans
      (Nat.add_le_add support width)
    intro r hr
    rcases Finset.mem_union.mp hr with fixed | primeFactor
    · have mem := seeds r fixed
      have info := Finset.mem_filter.mp mem
      exact ⟨Nat.prime_of_mem_primeFactors info.1,info.2.1,Or.inl mem⟩
    · have mem := Finset.mem_of_mem_erase primeFactor
      have rp := Nat.prime_of_mem_primeFactors mem
      have odd := Finset.ne_of_mem_erase primeFactor
      have divides : r ∣ (1+3^d)*(∏ i ∈ Finset.range k, m i) := Nat.dvd_of_mem_primeFactors mem
      refine ⟨rp,odd,Or.inr ?_⟩
      rcases rp.dvd_mul.mp divides with fromSeed | fromMult
      · exact Or.inl ⟨3,h3info.1,fun h => h3info.2.2 (Finset.mem_filter.mp h).2.2,fromSeed.trans seed⟩
      · obtain ⟨i,hi,dvd⟩ := (rp.prime.dvd_finsetProd_iff m).mp fromMult
        exact Or.inr ⟨i,Finset.mem_range.mp hi,dvd⟩
  · exact (Finset.card_le_card (ray_ternary_square_budget perfect inc edge cong h3 hq full)).trans support

end Erdos1052.ForcedCore
