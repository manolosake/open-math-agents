-- SPDX-License-Identifier: Apache-2.0
import Mathlib

/-! # Extracting a square root of a principal fractional ideal

The count of a prime ideal in a principal fractional ideal is the negative
logarithm of its multiplicative valuation. If all counts are even, halving
them in the prime ideal factorization gives a fractional ideal square root.
-/

namespace LeftToSolve.BSD

open NumberField FractionalIdeal IsDedekindDomain IsLocalization
open scoped NumberField nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K]

private theorem principal_count (P : HeightOneSpectrum (𝓞 K)) (z : Kˣ) :
    count K P (spanSingleton (𝓞 K)⁰ (z : K)) = -WithZero.log (P.valuation K (z : K)) := by
  classical
  obtain ⟨n,d,hd⟩ := IsLocalization.exists_mk'_eq (𝓞 K)⁰ (z : K)
  rw [IsFractionRing.mk'_eq_div] at hd
  have hn : n ≠ 0 := by
    intro h
    have := hd
    rw [h,map_zero,zero_div] at this
    exact z.ne_zero this.symm
  have hI : spanSingleton (𝓞 K)⁰ (z : K) ≠ 0 := spanSingleton_ne_zero_iff.mpr z.ne_zero
  have repr : spanSingleton (𝓞 K)⁰ (z : K) =
      spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) (d : 𝓞 K))⁻¹ *
        ((Ideal.span {n} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, ← hd, div_eq_mul_inv, mul_comm]
  rw [count_well_defined K P hI repr, ← hd, map_div₀, P.valuation_of_algebraMap,
    P.valuation_of_algebraMap, WithZero.log_div (P.intValuation_ne_zero n hn)
    (P.intValuation_ne_zero' d), P.intValuation_if_neg hn,
    P.intValuation_if_neg (nonZeroDivisors.coe_ne_zero d), WithZero.log_exp, WithZero.log_exp]
  abel

/-- A field element with even valuation at every finite prime has square principal ideal. -/
theorem principalIdeal_square_of_even_valuations (z : Kˣ)
    (h : ∀ P : HeightOneSpectrum (𝓞 K), Even (WithZero.log (P.valuation K (z : K)))) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, toPrincipalIdeal (𝓞 K) K z = I^2 := by
  classical
  let J := spanSingleton (𝓞 K)⁰ (z : K)
  have hJ : J ≠ 0 := spanSingleton_ne_zero_iff.mpr z.ne_zero
  let factors := fun P : HeightOneSpectrum (𝓞 K) =>
    (P.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (count K P J / 2)
  have finiteSupport : factors.HasFiniteMulSupport := by
    have hf := FractionalIdeal.finite_factors J
    rw [Filter.eventually_cofinite] at hf
    apply hf.subset
    intro P hp he
    change (P.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (count K P J / 2) ≠ 1 at hp
    exact hp (by rw [he]; simp)
  have squared : (∏ᶠ P, factors P)^2 = J := by
    rw [finprod_pow finiteSupport, ← finprod_heightOneSpectrum_factorization' K hJ]
    apply finprod_congr
    intro P
    change ((P.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ (count K P J / 2))^2 = _
    obtain ⟨k,hk⟩ := h P
    have e : count K P J = -(k+k) := (principal_count K P z).trans (congrArg Neg.neg hk)
    have q : count K P J / 2 * (2:ℤ) = count K P J := by omega
    rw [← zpow_natCast, ← zpow_mul]
    exact congrArg (fun a : ℤ => (P.asIdeal : FractionalIdeal (𝓞 K)⁰ K)^a) q
  have hn : (∏ᶠ P, factors P) ≠ 0 := by
    intro hh
    exact hJ (by simpa [hh] using squared.symm)
  refine ⟨Units.mk0 _ hn, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, coe_toPrincipalIdeal]
  exact squared.symm

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.principalIdeal_square_of_even_valuations
