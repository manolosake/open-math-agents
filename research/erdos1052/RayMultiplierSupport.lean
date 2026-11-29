import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# Repeated factors of bounded edge multipliers

Each selected edge of a prime ray contributes the factors of its multiplier
to the shift of a distinct simple prime. The unitary product identity pays
for all of these factors at once.
-/

namespace Erdos1052.ForcedCore

theorem ray_multiplier_power {n r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (odd : r≠2) {f m : ℕ → ℕ}
    (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i)
    (T : Finset ℕ) (uses : ∀ i ∈ T, r ∣ m i)
    (simple : ∀ i ∈ T, f (i+1) ∈ n.primeFactors ∧ n.factorization (f (i+1))=1) :
    T.card ≤ n.factorization r := by
  classical
  let g (i : ℕ) := f (i+1)
  let shift (p : ℕ) := 1+p^n.factorization p
  have inj : Set.InjOn g (↑T : Set ℕ) := by
    intro i _ j _ eq
    have h : i+1=j+1 := inc.injective eq
    omega
  have sub : T.image g ⊆ n.primeFactors := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (simple i hi).1
  have charge : r^T.card ∣ 2*n := calc
    r^T.card = ∏ _ ∈ T, r := by simp
    _ ∣ ∏ i ∈ T, shift (g i) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro i hi
      change r ∣ 1+(f (i+1))^n.factorization (f (i+1))
      rw [(simple i hi).2,pow_one,Nat.add_comm 1,edge i]
      exact (uses i hi).trans (dvd_mul_right _ _)
    _ = ∏ p ∈ T.image g, shift p := (Finset.prod_image inj).symm
    _ ∣ ∏ p ∈ n.primeFactors, shift p := Finset.prod_dvd_prod_of_subset _ _ shift sub
    _ = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect
  have cop := (Nat.coprime_primes rp Nat.prime_two).mpr odd
  exact (rp.pow_dvd_iff_le_factorization perfect.2.ne').mp ((cop.pow_left _).dvd_of_dvd_mul_left charge)

/-- A support budget is violated by one uniform prefix, independent of the size of n. -/
theorem ray_multiplier_missing_prefix {q B : ℕ} {f m : ℕ → ℕ}
    (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i)
    (R : Finset ℕ) (T : ℕ → Finset ℕ)
    (primes : ∀ r ∈ R, r.Prime ∧ r≠2)
    (twice : ∀ r ∈ R, 2≤(T r).card)
    (uses : ∀ r ∈ R, ∀ i ∈ T r, r ∣ m i)
    (excess : B < (({3,q} : Finset ℕ) ∪ R).card) :
    ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      3 ∈ S → q ∈ S → S.card ≤ B → ∃ j ≤ k, f j ∉ P := by
  classical
  let k := R.sup fun r => (T r).sup fun i => i+1
  refine ⟨k,?_⟩
  intro n perfect S P h3 hq count
  by_contra! full
  have forced : R ⊆ S := by
    intro r hr
    obtain ⟨rp,odd⟩ := primes r hr
    have support (i : ℕ) (hi : i ∈ T r) :
        f (i+1) ∈ n.primeFactors ∧ n.factorization (f (i+1))=1 := by
      have bound : i+1≤k :=
        (Finset.le_sup (f:=fun j => j+1) hi).trans
          (Finset.le_sup (f:=fun z => (T z).sup fun j => j+1) hr)
      have mem := Finset.mem_filter.mp (full (i+1) bound)
      exact ⟨mem.1,mem.2.2⟩
    have power := ray_multiplier_power perfect rp odd inc edge (T r) (uses r hr) support
    have two := (twice r hr).trans power
    have mem : r ∈ n.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr (by omega)
    exact Finset.mem_filter.mpr ⟨mem,odd,by omega⟩
  have sub : ({3,q} : Finset ℕ) ∪ R ⊆ S := by
    apply Finset.union_subset _ forced
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | h
    · exact h3
    · exact Finset.mem_singleton.mp h ▸ hq
  exact (Nat.not_lt_of_ge ((Finset.card_le_card sub).trans count)) excess

/-- A bounded multiplier word either misses a fixed prefix in every possible support,
or eventually uses a fixed set of recurring odd prime factors within the repeated-prime budget. -/
theorem ray_bounded_multiplier_alternative {q B M : ℕ} {f m : ℕ → ℕ}
    (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i) (bounded : ∀ i, m i≤M) :
    (∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      3 ∈ S → q ∈ S → S.card ≤ B → ∃ j ≤ k, f j ∉ P) ∨
    (∃ R : Finset ℕ, (({3,q} : Finset ℕ) ∪ R).card ≤ B ∧
      (∀ r ∈ R, r.Prime ∧ r≠2 ∧ ∀ N : ℕ, ∃ j ≥ N, r ∣ m j) ∧
      ∃ K : ℕ, ∀ j ≥ K, ∀ r : ℕ, r.Prime → r≠2 → r ∣ m j → r ∈ R) := by
  classical
  let recurs (r : ℕ) := ∀ N : ℕ, ∃ j ≥ N, r ∣ m j
  let C := (Finset.range (M+1)).filter fun r => r.Prime ∧ r≠2
  let R := C.filter recurs
  have known {r : ℕ} (hr : r ∈ R) : r.Prime ∧ r≠2 ∧ recurs r := by
    obtain ⟨hc,again⟩ := Finset.mem_filter.mp hr
    exact ⟨(Finset.mem_filter.mp hc).2.1,(Finset.mem_filter.mp hc).2.2,again⟩
  by_cases excess : B < (({3,q} : Finset ℕ) ∪ R).card
  · apply Or.inl
    have pair : ∀ r ∈ R, ∃ i j : ℕ, i≠j ∧ r ∣ m i ∧ r ∣ m j := by
      intro r hr
      have again := (known hr).2.2
      obtain ⟨i,_,hi⟩ := again 0
      obtain ⟨j,after,hj⟩ := again (i+1)
      exact ⟨i,j,by omega,hi,hj⟩
    choose! i j spec using pair
    apply ray_multiplier_missing_prefix inc edge R (fun r => {i r,j r})
      (fun _ h => ⟨(known h).1,(known h).2.1⟩) _ _ excess
    · intro r hr
      simp [(spec r hr).1]
    · intro r hr t ht
      rcases Finset.mem_insert.mp ht with h | h
      · exact h ▸ (spec r hr).2.1
      · exact Finset.mem_singleton.mp h ▸ (spec r hr).2.2
  · apply Or.inr
    refine ⟨R,Nat.le_of_not_lt excess,fun _ hr => known hr,?_⟩
    have stops : ∀ r ∈ C \ R, ∃ N : ℕ, ∀ j ≥ N, ¬r ∣ m j := by
      intro r hr
      by_contra! again
      have h := Finset.mem_sdiff.mp hr
      exact h.2 (Finset.mem_filter.mpr ⟨h.1,again⟩)
    choose! N bound using stops
    refine ⟨(C \ R).sup N,?_⟩
    intro j late r rp odd div
    have positive : 0 < m j := by
      by_contra! zero
      have eq := edge j
      rw [show m j=0 by omega,zero_mul] at eq
      omega
    have size := (Nat.le_of_dvd positive div).trans (bounded j)
    have hc : r ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rp,odd⟩
    by_contra missing
    have hr := Finset.mem_sdiff.mpr ⟨hc,missing⟩
    exact bound r hr j ((Finset.le_sup (f:=N) hr).trans late) div

end Erdos1052.ForcedCore
