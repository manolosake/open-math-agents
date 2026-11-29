import research.erdos1052.MultipleChains
import research.erdos1052.ChainJumpBounds

/-!
# The normalized product of the binary chains of a limiting support

A finite cover by disjoint binary chains gives an exact rational value for
the product of their normalized limits. Both the finite exceptional set
and the first prime of each chain contribute to the numerator.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

/-- The cover appearing in the registered finite-chain hypothesis. -/
structure BinaryRayCover (L : Set ℕ) where
  I : Finset ℕ
  D : Finset ℕ
  Q : ℕ → ℕ → ℕ
  e : ℕ → ℕ → ℕ
  nonempty : I.Nonempty
  cover : L = (D : Set ℕ) ∪ chainFamily I Q
  outside : ∀ i ∈ I, ∀ n, Q i n ∉ D
  apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))
  steps : ∀ i ∈ I, ∀ n, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n

theorem BinaryRayCover.ray_mem {L : Set ℕ} (R : BinaryRayCover L) {i : ℕ} (hi : i ∈ R.I)
    (n : ℕ) : R.Q i n ∈ L := (Set.ext_iff.mp R.cover _).mpr (Or.inr ⟨i,hi,n,rfl⟩)

theorem BinaryRayCover.exceptions_mem {L : Set ℕ} (R : BinaryRayCover L) :
    (R.D : Set ℕ) ⊆ L := fun _ hp => (Set.ext_iff.mp R.cover _).mpr (Or.inl hp)

def BinaryRayCover.firstSet {L : Set ℕ} (R : BinaryRayCover L) : Finset ℕ :=
  R.D ∪ R.I.image (fun i => R.Q i 0)

theorem BinaryRayCover.firstSet_mem {L : Set ℕ} (R : BinaryRayCover L) :
    (R.firstSet : Set ℕ) ⊆ L := by
  intro p hp
  rcases Finset.mem_union.mp hp with hd | head
  · exact R.exceptions_mem hd
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp head
    exact R.ray_mem hi 0

theorem BinaryRayCover.firstSet_shifts {L : Set ℕ} (R : BinaryRayCover L) :
    shifts R.firstSet = shifts R.D * ∏ i ∈ R.I, (R.Q i 0+1) := by
  classical
  have dis : Disjoint R.D (R.I.image (fun i => R.Q i 0)) := by
    apply Finset.disjoint_left.mpr
    intro p pd head
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp head
    exact R.outside i hi 0 pd
  have inj : Set.InjOn (fun i => R.Q i 0) (R.I : Set ℕ) := by
    intro i hi j hj h
    by_contra ne
    exact Set.disjoint_left.mp (R.apart i hi j hj ne) ⟨0,rfl⟩ ⟨0,h.symm⟩
  simp only [BinaryRayCover.firstSet,shifts,Finset.prod_union dis,Finset.prod_image inj]
  simp only [Nat.add_comm 1]

theorem BinaryRayCover.normalized_product {c : ℕ} {L : Set ℕ} (R : BinaryRayCover L)
    (hc : 0<c) (H : LimitingSupport c L) :
    (∏ i ∈ R.I, normalizedChainLimit (R.Q i) (R.e i)) =
      ((sigma c*shifts R.firstSet:ℕ):ℝ)/((2*c*supportProd R.D:ℕ):ℝ) := by
  classical
  have pr (i : ℕ) (hi : i ∈ R.I) (n : ℕ) := (H.primes _ (R.ray_mem hi n)).1
  have inc (i : ℕ) (hi : i ∈ R.I) : StrictMono (R.Q i) :=
    chain_strictMono (pr i hi) (fun n => (R.steps i hi n).1) (fun n => (R.steps i hi n).2)
  let T (n : ℕ) := R.I.biUnion (fun i => chainPrefix (R.Q i) n)
  let E (n : ℕ) := R.D ∪ T n
  have pref {i n p : ℕ} (hp : p ∈ chainPrefix (R.Q i) n) : p ∈ Set.range (R.Q i) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨j,rfl⟩
  have sub (n : ℕ) : (E n : Set ℕ) ⊆ L := by
    intro p hp
    rcases Finset.mem_union.mp hp with pd | pt
    · exact R.exceptions_mem pd
    · obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp pt
      obtain ⟨j,rfl⟩ := pref mem
      exact R.ray_mem hi j
  have cover (p : ℕ) (hp : p ∈ L) : ∀ᶠ n in atTop, p ∈ E n := by
    rw [R.cover] at hp
    rcases hp with h | ⟨i,hi,j,rfl⟩
    · exact Eventually.of_forall fun _ => Finset.mem_union_left _ h
    · filter_upwards [eventually_ge_atTop j] with n hn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr
        ⟨j,Finset.mem_range.mpr (by omega),rfl⟩⟩)
  have split (n : ℕ) :
      realAbundancy (E n) = realAbundancy R.D * ∏ i ∈ R.I, chainProduct (R.Q i) n := by
    have dt : Disjoint R.D (T n) := by
      apply Finset.disjoint_left.mpr
      intro p pd pt
      obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp pt
      obtain ⟨j,rfl⟩ := pref mem
      exact R.outside i hi j pd
    have pp : Set.PairwiseDisjoint (R.I : Set ℕ) (fun i => chainPrefix (R.Q i) n) := by
      intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro p pi pj
      exact Set.disjoint_left.mp (R.apart i hi j hj ne) (pref pi) (pref pj)
    have prod : (∏ i ∈ R.I, realAbundancy (chainPrefix (R.Q i) n)) =
        ∏ i ∈ R.I, chainProduct (R.Q i) n :=
      Finset.prod_congr rfl fun i hi => realAbundancy_chainPrefix (R.Q i) (inc i hi).injective n
    rw [← prod]
    simp [E,T,realAbundancy,Finset.prod_union dt,Finset.prod_biUnion pp]
  have conv := limiting_product_of_exhaustion H E sub cover
  have norms := tendsto_finsetProd R.I (fun i hi =>
    (normalized_chain_limit_spec (fun n => (pr i hi n).one_lt)
      (fun n => (R.steps i hi n).1) (fun n => (R.steps i hi n).2)).2.1)
  let rhs : ℝ := realAbundancy R.D * ∏ i ∈ R.I, ((R.Q i 0:ℝ)+1)
  have const (n : ℕ) :
      realAbundancy (E n) * (∏ i ∈ R.I, chainUpper (R.Q i) (R.e i) n) = rhs := by
    rw [split,mul_assoc,← Finset.prod_mul_distrib]
    apply congrArg (realAbundancy R.D * ·)
    exact Finset.prod_congr rfl fun i hi => chain_product_normalized (fun j => (pr i hi j).pos)
      (fun j => (R.steps i hi j).2) n
  have limits : coreLimit c * (∏ i ∈ R.I, normalizedChainLimit (R.Q i) (R.e i)) = rhs :=
    tendsto_nhds_unique ((conv.mul norms).congr const) tendsto_const_nhds
  have pd (q : ℕ) (hq : q ∈ R.D) := (H.primes q (R.exceptions_mem hq)).1.pos
  have dp : 0<supportProd R.D := Finset.prod_pos pd
  have cs : 0<sigma c := Finset.prod_pos fun p _ => by omega
  dsimp only [rhs] at limits
  rw [coreLimit,realAbundancy_eq_ratio pd] at limits
  rw [R.firstSet_shifts]
  push_cast
  field_simp at limits ⊢
  nlinarith only [limits]

end Erdos1052.ForcedCore
