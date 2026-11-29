import research.erdos1052.RayMultiplierAlphabet

/-!
# Divisibility accounting for the ternary seed and an entire ray prefix

Each embedded successor is a different simple component. Its shift is exactly
the product of its multiplier and its predecessor. The separate component at
3 supplies the seed at the same time. A square in their combined cofactor
therefore forces an odd prime to be repeated, even if each source individually
contains the prime only once.
-/

namespace Erdos1052.ForcedCore

theorem ray_ternary_cofactor_dvd {n d k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    {f m : ℕ → ℕ} (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i)
    (three : 3 ∈ n.primeFactors) (repeated : n.factorization 3≠1)
    (cong : n.factorization 3%(2*d)=d)
    (full : ∀ j ≤ k, f j ∈ n.primeFactors ∧ n.factorization (f j)=1) :
    ((1+3^d)*(∏ i ∈ Finset.range k, m i)) * (∏ i ∈ Finset.range k, f i) ∣ 2*n := by
  classical
  let g (i : ℕ) := f (i+1)
  let T := (Finset.range k).image g
  let shift (p : ℕ) := 1+p^n.factorization p
  have inj : Set.InjOn g (↑(Finset.range k) : Set ℕ) := by
    intro i _ j _ eq
    have h : i+1=j+1 := inc.injective eq
    omega
  have sub : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (full (i+1) (Finset.mem_range.mp hi)).1
  have disj : 3 ∉ T := by
    intro ht
    obtain ⟨i,hi,same⟩ := Finset.mem_image.mp ht
    exact repeated (same ▸ (full (i+1) (Finset.mem_range.mp hi)).2)
  have each (i : ℕ) (hi : i ∈ Finset.range k) : shift (g i)=m i*f i := by
    change 1+f (i+1)^n.factorization (f (i+1))=m i*f i
    rw [(full (i+1) (Finset.mem_range.mp hi)).2,pow_one,Nat.add_comm 1,edge]
  have values : (∏ i ∈ Finset.range k, m i*f i)=∏ p ∈ T, shift p := by
    rw [Finset.prod_image inj]
    exact Finset.prod_congr rfl (fun i hi => (each i hi).symm)
  have seed : 1+3^d ∣ shift 3 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul cong
  calc
    ((1+3^d)*(∏ i ∈ Finset.range k, m i)) * (∏ i ∈ Finset.range k, f i)
        = (1+3^d)*(∏ i ∈ Finset.range k, m i*f i) := by rw [Finset.prod_mul_distrib,mul_assoc]
    _ ∣ shift 3 * (∏ p ∈ T, shift p) := mul_dvd_mul seed (dvd_of_eq values)
    _ = ∏ p ∈ insert 3 T, shift p := (Finset.prod_insert disj).symm
    _ ∣ ∏ p ∈ n.primeFactors, shift p :=
      Finset.prod_dvd_prod_of_subset _ _ shift (Finset.insert_subset three sub)
    _ = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect

theorem ray_ternary_square_budget {n d q k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    {f m : ℕ → ℕ} (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i)
    (cong : n.factorization 3%(2*d)=d) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let C := (1+3^d)*(∏ i ∈ Finset.range k, m i)
    3 ∈ S → q ∈ S → (∀ j ≤ k, f j ∈ P) →
    ({3,q} : Finset ℕ) ∪ (C.primeFactors.erase 2).filter (fun r => r^2 ∣ C) ⊆ S := by
  classical
  intro S P C h3 hq full
  apply Finset.union_subset
  · exact Finset.insert_subset h3 (Finset.singleton_subset_iff.mpr hq)
  intro r hr
  obtain ⟨hm,sq⟩ := Finset.mem_filter.mp hr
  have rp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hm)
  have odd := Finset.ne_of_mem_erase hm
  have rhs := ray_ternary_cofactor_dvd perfect inc edge (Finset.mem_filter.mp h3).1
    (Finset.mem_filter.mp h3).2.2 cong (fun j hj => ⟨(Finset.mem_filter.mp (full j hj)).1,
      (Finset.mem_filter.mp (full j hj)).2.2⟩)
  have charge : r^2 ∣ 2*n := (sq.trans (dvd_mul_right C _)).trans rhs
  have cop := (Nat.coprime_primes rp Nat.prime_two).mpr odd
  have two := (rp.pow_dvd_iff_le_factorization perfect.2.ne').mp ((cop.pow_left 2).dvd_of_dvd_mul_left charge)
  have mem : r ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  exact Finset.mem_filter.mpr ⟨mem,odd,by omega⟩

end Erdos1052.ForcedCore
