import research.erdos1052.LimitCriterion
import research.erdos1052.BinaryPrimeChain

/-!
# A limiting support cannot have a single binary prime chain as its tail

Every increasing exhaustion of a limiting support has the same rational
product. A finite prefix changes this limit by a rational factor. Thus a
single infinite chain q(n+1)+1=2^e(n)q(n) outside a finite set is excluded.
The finite prime-chain method for unitary perfect numbers is due to
S. W. Graham (1989).
-/

namespace Erdos1052.ForcedCore

open Filter Topology

theorem realAbundancy_mono {D E : Finset ℕ} (h : D ⊆ E) (pos : ∀ q ∈ E, 0 < q) :
    realAbundancy D ≤ realAbundancy E := by
  unfold realAbundancy
  apply (Rat.cast_le (K := ℝ)).mpr
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro q _
    unfold abundance
    positivity
  · intro q hq _
    have hp : (0:ℚ) < q := by exact_mod_cast pos q hq
    apply (le_div_iff₀ hp).mpr
    linarith

theorem limiting_product_of_exhaustion {c : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (E : ℕ → Finset ℕ) (sub : ∀ n, (E n : Set ℕ) ⊆ L)
    (cover : ∀ p ∈ L, ∀ᶠ n in atTop, p ∈ E n) :
    Tendsto (fun n => realAbundancy (E n)) atTop (𝓝 (coreLimit c)) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨K,hK⟩ := ((tendsto_order.mp H.product).1 x hx).exists
    have he : ∀ᶠ n in atTop, ∀ p ∈ supportPrefix L K, p ∈ E n :=
      (eventually_all_finset _).mpr fun p hp => cover p (Finset.mem_filter.mp hp).2
    filter_upwards [he] with n hn
    exact hK.trans_le (realAbundancy_mono (fun p hp => hn p hp)
      (fun q hq => (H.primes q (sub n hq)).1.pos))
  · intro x hx
    apply Eventually.of_forall
    intro n
    exact (strict_abundancy_of_ratio (fun p hp => (H.primes p (sub n hp)).1.pos)
      (H.deficient (E n) (sub n))).trans hx

def chainPrefix (q : ℕ → ℕ) (n : ℕ) : Finset ℕ := (Finset.range (n+1)).image q

theorem realAbundancy_chainPrefix (q : ℕ → ℕ) (hq : Function.Injective q) (n : ℕ) :
    realAbundancy (chainPrefix q n) = chainProduct q n := by
  unfold realAbundancy chainPrefix chainProduct
  rw [Finset.prod_image (fun _ _ _ _ h => hq h)]
  push_cast
  simp [abundance]

def HasBinaryChainTail (L : Set ℕ) : Prop :=
  ∃ (D : Finset ℕ) (q e : ℕ → ℕ), L = (D : Set ℕ) ∪ Set.range q ∧
    (∀ n, q n ∉ D) ∧ (∀ n, 0 < e n) ∧ (∀ n, q (n+1)+1 = 2^(e n)*q n)

theorem limiting_support_no_single_chain {c : ℕ} {L : Set ℕ} (hc : 0<c)
    (H : LimitingSupport c L) : ¬HasBinaryChainTail L := by
  classical
  rintro ⟨D,q,e,hL,hdis,he,hs⟩
  have hD : (D : Set ℕ) ⊆ L := fun p hp => hL ▸ Or.inl hp
  have hq (n : ℕ) : q n ∈ L := hL ▸ Or.inr ⟨n,rfl⟩
  have pr (n : ℕ) := (H.primes (q n) (hq n)).1
  have ho (n : ℕ) := (H.primes (q n) (hq n)).2.1
  have inc := chain_strictMono pr he hs
  let E (n : ℕ) := D ∪ chainPrefix q n
  have sub (n : ℕ) : (E n : Set ℕ) ⊆ L := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hD h
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact hq j
  have cover (p : ℕ) (hp : p ∈ L) : ∀ᶠ n in atTop, p ∈ E n := by
    rw [hL] at hp
    rcases hp with h | ⟨j,rfl⟩
    · exact Eventually.of_forall fun _ => Finset.mem_union_left _ h
    · filter_upwards [eventually_ge_atTop j] with n hn
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
  have split (n : ℕ) : realAbundancy (E n) = realAbundancy D*chainProduct q n := by
    have disj : Disjoint D (chainPrefix q n) := by
      apply Finset.disjoint_left.mpr
      intro p hp hc
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
      exact hdis j hp
    rw [← realAbundancy_chainPrefix q inc.injective n]
    unfold E realAbundancy
    rw [Finset.prod_union disj,Rat.cast_mul]
  have posD (p : ℕ) (hp : p ∈ D) := (H.primes p (hD hp)).1.pos
  have dp : 0 < supportProd D := Finset.prod_pos posD
  have ds : 0 < shifts D := Finset.prod_pos fun p hp => by omega
  have cs : 0 < sigma c := Finset.prod_pos fun p hp => by omega
  have Apos : 0 < realAbundancy D := by
    rw [realAbundancy_eq_ratio posD]
    exact div_pos (by exact_mod_cast ds) (by exact_mod_cast dp)
  have hlim := (limiting_product_of_exhaustion H E sub cover).div_const (realAbundancy D)
  have hval (n : ℕ) : realAbundancy (E n) / realAbundancy D = chainProduct q n := by
    rw [split,mul_div_cancel_left₀ _ Apos.ne']
  have hfin := hlim.congr hval
  have hrat : coreLimit c / realAbundancy D =
      ((2*c*supportProd D:ℕ):ℝ)/((sigma c*shifts D:ℕ):ℝ) := by
    rw [coreLimit,realAbundancy_eq_ratio posD]
    push_cast
    have hcs : (sigma c:ℝ) ≠ 0 := by exact_mod_cast cs.ne'
    have hds : (shifts D:ℝ) ≠ 0 := by exact_mod_cast ds.ne'
    have hdp : (supportProd D:ℝ) ≠ 0 := by exact_mod_cast dp.ne'
    field_simp
  rw [hrat] at hfin
  exact chain_no_rational_product pr ho he hs _ _ (by positivity) (Nat.mul_pos cs ds) hfin

theorem registered_failure_has_non_chain_limit
    (hf : ¬OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1) :
    ∃ c : ℕ, Odd c ∧ (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) ∧
      ∃ L : Set ℕ, LimitingSupport c L ∧ ¬HasBinaryChainTail L := by
  obtain ⟨c,hc,hpow,L,hL⟩ := limit_obstruction_of_registered_failure hf
  exact ⟨c,hc,hpow,L,hL,limiting_support_no_single_chain hc.pos hL⟩

end Erdos1052.ForcedCore
