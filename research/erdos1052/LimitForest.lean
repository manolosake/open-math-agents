import research.erdos1052.SingleChainLimit

/-!
# Ascending prime orbits in a limiting support

An odd prime in the support divides at most one shifted prime. Except for
Mersenne primes and finitely many parents of core divisors, every support
prime has a smaller odd child in the same set. The unique upward parent
therefore generates all of the support from the possible initial primes.
-/

namespace Erdos1052.ForcedCore

def limitParents (L : Set ℕ) (p : ℕ) : Set ℕ := {q | q ∈ L ∧ p ∣ 1+q}

open Classical in
theorem limit_parent_card {c p : ℕ} {L : Set ℕ} (H : LimitingSupport c L) (pr : p.Prime)
    (ho : p ≠ 2) {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ limitParents L p) :
    D.card ≤ c.factorization p + if p ∈ L then 1 else 0 := by
  classical
  have sub : (D : Set ℕ) ⊆ L := fun q hq => (hD hq).1
  have hd : p^D.card ∣ shifts D := by
    simpa [shifts] using Finset.prod_dvd_prod_of_dvd (s := D) (fun _ => p)
      (fun q => 1+q) (fun q hq => (hD hq).2)
  have nz : sigma c*shifts D ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have hg := (pr.pow_dvd_iff_le_factorization nz).mp (dvd_mul_of_dvd_right hd (sigma c))
  exact hg.trans (H.capacity D sub p ho)

theorem limit_parents_finite {c p : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (pr : p.Prime) (ho : p ≠ 2) : (limitParents L p).Finite := by
  classical
  by_contra hinf
  let b := c.factorization p + if p ∈ L then 1 else 0
  obtain ⟨D,sub,sz⟩ := Set.Infinite.exists_subset_card_eq hinf (b+1)
  have le : D.card ≤ b := limit_parent_card H pr ho sub
  omega

theorem limit_parent_unique {c p x y : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hp : p ∈ L) (hx : x ∈ limitParents L p) (hy : y ∈ limitParents L p) : x=y := by
  classical
  by_contra hne
  have sub : (({x,y} : Finset ℕ) : Set ℕ) ⊆ limitParents L p := by
    intro t ht
    rcases Finset.mem_insert.mp ht with h | h
    · exact h ▸ hx
    · exact Finset.mem_singleton.mp h ▸ hy
  have h := limit_parent_card H (H.primes p hp).1 (H.primes p hp).2.1 sub
  simp [hne,hp,Nat.factorization_eq_zero_of_not_dvd (H.primes p hp).2.2] at h

def mersenneSupport (L : Set ℕ) : Set ℕ := {q ∈ L | ∃ k : ℕ, 1+q = 2^k}

def limitRoots (c : ℕ) (L : Set ℕ) : Set ℕ := mersenneSupport L ∪
  ⋃ p ∈ (c.primeFactors.filter (· ≠ 2) : Set ℕ), limitParents L p

theorem limit_roots_finite {c : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hm : (mersenneSupport L).Finite) : (limitRoots c L).Finite := by
  apply hm.union
  apply (c.primeFactors.filter (· ≠ 2)).finite_toSet.biUnion
  intro p hp
  exact limit_parents_finite H (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (Finset.mem_filter.mp hp).2

theorem limit_descending_child {c q : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
    (hq : q ∈ L) (hn : q ∉ limitRoots c L) : ∃ p ∈ L, p < q ∧ p ∣ 1+q := by
  classical
  have hm : ¬∃ k : ℕ, 1+q = 2^k := fun h => hn (Or.inl ⟨hq,h⟩)
  obtain ⟨p,pr,ho,hd⟩ := odd_factor_of_shift hm
  have hnc : ¬p ∣ c := by
    intro hpc
    apply hn
    right
    apply Set.mem_iUnion.mpr
    refine ⟨p,Set.mem_iUnion.mpr ⟨?_,hq,hd⟩⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hpc,hc.ne'⟩,ho⟩
  have hsub : (({q} : Finset ℕ) : Set ℕ) ⊆ L := by simpa using hq
  have hp := H.forced {q} hsub p pr ho hnc
    (dvd_mul_of_dvd_right (by simpa [shifts] using hd) (sigma c))
  have hs := child_size (H.primes q hq).1 (H.primes q hq).2.1 pr ho hd
  have h2 := pr.two_le
  exact ⟨p,hp,by omega,hd⟩

noncomputable def ascendingParent (L : Set ℕ) (p : ℕ) : ℕ := by
  classical exact if h : ∃ q, q ∈ limitParents L p then h.choose else p

theorem ascendingParent_eq {c p q : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hp : p ∈ L) (hq : q ∈ limitParents L p) : ascendingParent L p = q := by
  classical
  have ex : ∃ t, t ∈ limitParents L p := ⟨q,hq⟩
  rw [ascendingParent,dif_pos ex]
  exact limit_parent_unique H hp ex.choose_spec hq

theorem limit_reached_from_root {c : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
    (q : ℕ) (hq : q ∈ L) : ∃ r ∈ limitRoots c L, ∃ n : ℕ, (ascendingParent L)^[n] r = q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases root : q ∈ limitRoots c L
    · exact ⟨q,root,0,rfl⟩
    · obtain ⟨p,hp,lt,hd⟩ := limit_descending_child hc H hq root
      obtain ⟨r,hr,n,hn⟩ := ih p lt hp
      refine ⟨r,hr,n+1,?_⟩
      rw [Function.iterate_succ_apply',hn]
      exact ascendingParent_eq H hp ⟨hq,hd⟩

end Erdos1052.ForcedCore
