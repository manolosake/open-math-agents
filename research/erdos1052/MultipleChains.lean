import research.erdos1052.PureOrbit

/-!
# Structural alternatives for an infinite limiting support

If it contains only finitely many Mersenne primes, removing finitely many
primes leaves finitely many pairwise disjoint infinite binary prime chains.
There are at least two chains, since one has irrational Euler product.
-/

namespace Erdos1052.ForcedCore

def chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
  {p | ∃ r ∈ R, p ∈ Set.range (Q r)}

def HasMultipleBinaryTails (L : Set ℕ) : Prop :=
  ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
    L = (D : Set ℕ) ∪ chainFamily R Q ∧
    (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
    (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
    (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)

theorem finite_mersennes_force_multiple_chains {c : ℕ} {L : Set ℕ} (hc : 0<c)
    (H : LimitingSupport c L) (hm : (mersenneSupport L).Finite) : HasMultipleBinaryTails L := by
  classical
  obtain ⟨R,mem,inf,dis,rem⟩ := limit_disjoint_orbits hc H hm
  obtain ⟨K,steps⟩ := pure_orbit_steps hc H hm R mem inf dis rem
  let f := ascendingParent L
  let Q (r n : ℕ) := f^[K+n] r
  let U := chainFamily R Q
  let e (r n : ℕ) := if hr : r ∈ R then (steps r hr (K+n) (by omega)).choose else 1
  have eq (r n : ℕ) (hr : r ∈ R) : 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n := by
    simpa only [e,dif_pos hr,Q,f,Nat.add_assoc] using (steps r hr (K+n) (by omega)).choose_spec
  have into (r : ℕ) : Set.range (Q r) ⊆ orbitValues f r := fun x ⟨n,hn⟩ => ⟨K+n,hn⟩
  have umem : U ⊆ L := by
    rintro x ⟨r,hr,n,rfl⟩
    exact limit_orbit_mem (mem r hr) (K+n)
  let A := R.biUnion (fun r => (Finset.range K).image (fun n => f^[n] r))
  have hf : (L \ U).Finite := by
    apply (rem.union A.finite_toSet).subset
    intro x hx
    by_cases hd : x ∈ orbitFamily f R
    · right
      obtain ⟨r,hr,n,hn⟩ := hd
      change f^[n] r=x at hn
      have small : n<K := by
        by_contra! hlarge
        apply hx.2
        refine ⟨r,hr,n-K,?_⟩
        change f^[K+(n-K)] r=x
        rwa [Nat.add_sub_of_le hlarge]
      exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr small,hn⟩⟩
    · exact Or.inl ⟨hx.1,hd⟩
  let D := hf.toFinset
  have cover : L = (D : Set ℕ) ∪ U := by
    ext x
    constructor
    · intro hx
      by_cases h : x ∈ U
      · exact Or.inr h
      · exact Or.inl (hf.mem_toFinset.mpr ⟨hx,h⟩)
    · rintro (hd | hu)
      · exact (hf.mem_toFinset.mp hd).1
      · exact umem hu
  have noD (r : ℕ) (hr : r ∈ R) (n : ℕ) : Q r n ∉ D := fun hd =>
    (hf.mem_toFinset.mp hd).2 ⟨r,hr,n,rfl⟩
  have apart (r : ℕ) (hr : r ∈ R) (s : ℕ) (hs : s ∈ R) (ne : r ≠ s) :
      Disjoint (Set.range (Q r)) (Set.range (Q s)) := (dis r hr s hs ne).mono (into r) (into s)
  have card : 2 ≤ R.card := by
    by_contra! hsmall
    rcases Nat.eq_zero_or_pos R.card with hz | hz
    · have hr := Finset.card_eq_zero.mp hz
      have hU : U=∅ := by ext x; simp [U,chainFamily,hr]
      exact H.infinite (by simpa [hU] using hf)
    · obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show R.card=1 by omega)
      have rm : r ∈ R := by simp [hr]
      have hU : U=Set.range (Q r) := by ext x; simp [U,chainFamily,hr]
      exact limiting_support_no_single_chain hc H ⟨D,Q r,e r,cover.trans (by rw [hU]),
        noD r rm,fun n => (eq r n rm).1,fun n => (eq r n rm).2⟩
  exact ⟨R,D,Q,e,card,cover,noD,apart,fun r hr n => eq r n hr⟩

theorem registered_failure_forest_alternatives
    (h : ¬OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1) :
    ∃ c : ℕ, Odd c ∧ (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) ∧
      ∃ L : Set ℕ, LimitingSupport c L ∧
        ((mersenneSupport L).Infinite ∨ HasMultipleBinaryTails L) := by
  classical
  obtain ⟨c,hc,hpow,L,hL⟩ := limit_obstruction_of_registered_failure h
  refine ⟨c,hc,hpow,L,hL,?_⟩
  by_cases hf : (mersenneSupport L).Finite
  · exact Or.inr (finite_mersennes_force_multiple_chains hc.pos hL hf)
  · exact Or.inl hf

end Erdos1052.ForcedCore
