import research.erdos1052.ResidualCompletion
import research.erdos1052.RegisteredChainWindows

/-!
# Actual completions after removing the first vertices of the limiting rays

The reduced odd denominator of the limiting forest also supplies the exact
odd balance of every late finite completion outside its first vertices.
This ties the rational forest product to the samples being studied in H3.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

theorem BinaryRayCover.firstSet_supportProd {L : Set ℕ} (R : BinaryRayCover L) :
    supportProd R.firstSet = supportProd R.D * ∏ i ∈ R.I, R.Q i 0 := by
  classical
  have dis : Disjoint R.D (R.I.image (fun i => R.Q i 0)) := by
    apply Finset.disjoint_left.mpr
    intro p pd head
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp head
    exact R.outside i hi 0 pd
  have inj : Set.InjOn (fun i => R.Q i 0) (R.I : Set ℕ) := by
    intro i hi j hj eq
    by_contra ne
    exact Set.disjoint_left.mp (R.apart i hi j hj ne) ⟨0,rfl⟩ ⟨0,eq.symm⟩
  simp only [BinaryRayCover.firstSet,supportProd,Finset.prod_union dis,Finset.prod_image inj]

theorem BinaryRayCover.residual_parameters {c : ℕ} {L : Set ℕ} (R : BinaryRayCover L)
    (hc : Odd c) (H : LimitingSupport c L) :
    ∃ b T : ℕ, 0<T ∧ Odd T ∧ T ∣ c*supportProd R.D ∧
      (∀ t ∈ c.primeFactors, T.factorization t =
        c.factorization t-(sigma c*shifts R.firstSet).factorization t) ∧
      sigma c*shifts R.firstSet*(T*∏ i ∈ R.I, R.Q i 0) =
        2*c*supportProd R.firstSet*2^b := by
  obtain ⟨b,T,tp,odd,div,_,fac,two,vals,_⟩ := R.normalized_product_odd_denominator hc H
  let K := ordCompl[2] (sigma c*shifts R.firstSet)
  change c*supportProd R.D = K*T at fac
  have split := Nat.ordProj_mul_ordCompl_eq_self (sigma c*shifts R.firstSet) 2
  change 2^((sigma c*shifts R.firstSet).factorization 2)*
    K = sigma c*shifts R.firstSet at split
  rw [two,pow_succ] at split
  refine ⟨b,T,tp,odd,div,vals,?_⟩
  rw [← split,R.firstSet_supportProd]
  calc
    (2^b*2*K)*(T*∏ i ∈ R.I, R.Q i 0) =
        2^b*2*(K*T)*(∏ i ∈ R.I, R.Q i 0) := by ring
    _ = _ := by rw [← fac]; ring

theorem BinaryRayCover.eventual_residual_balance {c : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (R : BinaryRayCover L) (hc : Odd c)
    (data : ∀ n, SeedSupportData c (a n) (S n)) (hs : SupportStabilizes S L)
    (value : Tendsto (fun k => realAbundancy (supportPrefix L k)) atTop (𝓝 (coreLimit c))) :
    ∃ b T : ℕ, 0<T ∧ Odd T ∧ T ∣ c*supportProd R.D ∧
      (∀ t ∈ c.primeFactors, T.factorization t =
        c.factorization t-(sigma c*shifts R.firstSet).factorization t) ∧
      ∀ᶠ n in atTop,
        R.firstSet ⊆ S n ∧
        (2^(a n)+1)*2^b*shifts (S n\R.firstSet) =
          2^(a n)*(T*∏ i ∈ R.I, R.Q i 0)*supportProd (S n\R.firstSet) ∧
        (2^(a n)+1)*ordCompl[2] (shifts (S n\R.firstSet)) =
          (T*∏ i ∈ R.I, R.Q i 0)*supportProd (S n\R.firstSet) := by
  have H := R.stable_data_support hc data hs value
  obtain ⟨b,T,tp,odd,div,vals,eq⟩ := R.residual_parameters hc H
  have headsOdd : Odd (∏ i ∈ R.I, R.Q i 0) := by
    apply Finset.prod_induction (fun i => R.Q i 0) Odd (fun _ _ => Odd.mul) odd_one
    intro i hi
    have pr := H.primes _ (R.ray_mem hi 0)
    exact pr.1.odd_of_ne_two pr.2.1
  refine ⟨b,T,tp,odd,div,vals,?_⟩
  filter_upwards [stable_finite_subset hs R.firstSet_mem] with n sub
  exact ⟨sub,residual_completion_balance ((data n).completion hc) sub eq,
    residual_completion_odd_balance ((data n).completion hc) (by have := (data n).exponent; omega)
      (data n).not_two sub (odd.mul headsOdd) eq⟩

end Erdos1052.ForcedCore
