-- SPDX-License-Identifier: Apache-2.0
import DescentPrimeResidues234446
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-!
# Even finite-place valuations in the two-descent for 234446.a1

The nonintegral-coordinate case follows from valuation dominance.
In the integral-coordinate case, at most one prime of residue degree
one contributes to the norm of the numerator above each rational prime.
-/

namespace LeftToSolve.BSD.Curve234446

open IsDedekindDomain Module
open scoped NumberField WithZero

private theorem embed_coordinate (x : ℚ) :
    algebraMap ℚ CubicField x =
      (algebraMap (𝓞 CubicField) CubicField (x.num : 𝓞 CubicField)) /
        (algebraMap (𝓞 CubicField) CubicField (x.den : 𝓞 CubicField)) := by
  have h := congrArg (algebraMap ℚ CubicField) x.num_div_den
  simpa only [map_div₀, map_intCast, map_natCast] using h.symm

private theorem embed_descentNumerator (x : ℚ) :
    algebraMap (𝓞 CubicField) CubicField (descentNumerator x.num (x.den : ℤ)) =
      algebraMap ℚ CubicField (x.den : ℚ) * shortDescentValue (-1267 : ℚ) 17230 x := by
  have hb : (x.den : CubicField) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hx := (eq_div_iff hb).mp (by
    simpa only [map_intCast, map_natCast] using embed_coordinate x)
  simp only [descentNumerator, map_sub, map_mul, map_intCast, Int.cast_natCast,
    map_natCast, descentInteger_embed, shortDescentValue]
  change (x.num : CubicField) - (x.den : CubicField) * _ =
    (x.den : CubicField) * ((algebraMap ℚ CubicField) x - _)
  linear_combination -hx

private theorem descentNorm_square {x y : ℚ} (hPoint : shortModel.Equation x y) :
    Algebra.norm ℚ (shortDescentValue (-1267 : ℚ) 17230 x) = y ^ 2 := by
  rw [WeierstrassCurve.Affine.equation_iff] at hPoint
  simp only [shortModel, shortCurve] at hPoint
  refine (shortDescentValue_norm (-1267 : ℚ) 17230 x).trans ?_
  linear_combination -hPoint

private theorem numerator_norm_eq {x y : ℚ} (hPoint : shortModel.Equation x y) :
    ((Algebra.norm ℤ (descentNumerator x.num (x.den : ℤ)) : ℤ) : ℚ) =
      (x.den : ℚ) ^ 3 * y ^ 2 := by
  change algebraMap ℤ ℚ (Algebra.norm ℤ (descentNumerator x.num (x.den : ℤ))) = _
  rw [← Algebra.intNorm_eq_norm]
  calc
    _ = Algebra.norm ℚ (algebraMap (𝓞 CubicField) CubicField (descentNumerator x.num (x.den : ℤ))) :=
      Algebra.algebraMap_intNorm (K := ℚ) (L := CubicField) _
    _ = _ := by
      rw [embed_descentNumerator, map_mul, Algebra.norm_algebraMap_of_basis reducedBasis,
        Fintype.card_fin, descentNorm_square hPoint]

private theorem numerator_norm_valuation {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hPoint : shortModel.Equation x y) (hDen : ¬p ∣ x.den) :
    (padicValNat p (Ideal.absNorm (Ideal.span {descentNumerator x.num (x.den : ℤ)})) : ℤ) =
      2 * padicValRat p y := by
  have hy : y ≠ 0 := by
    intro hz
    have h := descentNorm_square hPoint
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at h
    exact shortDescentValue_ne_zero (-1267 : ℚ) 17230 x (Algebra.norm_eq_zero_iff.mp h)
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  rw [Ideal.absNorm_span_singleton]
  change (padicValInt p (Algebra.norm ℤ (descentNumerator x.num (x.den : ℤ))) : ℤ) = _
  rw [← padicValRat.of_int, numerator_norm_eq hPoint,
    padicValRat.mul (pow_ne_zero 3 hd) (pow_ne_zero 2 hy), padicValRat.pow, padicValRat.pow,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hDen]
  simp

/-- Every finite-place valuation of the two-descent element is even. -/
theorem descentValue_valuation_log_even (P : HeightOneSpectrum (𝓞 CubicField))
    {x y : ℚ} (hPoint : shortModel.Equation x y) :
    Even (WithZero.log (P.valuation CubicField (shortDescentValue (-1267 : ℚ) 17230 x))) := by
  let p := (P.asIdeal.under ℤ).absNorm
  have : NeZero P.asIdeal := ⟨P.ne_bot⟩
  have hp : p.Prime := Nat.absNorm_under_prime P.asIdeal
  have : Fact p.Prime := ⟨hp⟩
  have hpMem : (p : 𝓞 CubicField) ∈ P.asIdeal := Int.absNorm_under_mem P.asIdeal
  have hDen₀ : (x.den : 𝓞 CubicField) ≠ 0 := by exact_mod_cast x.den_ne_zero
  by_cases hDiv : (p : ℤ) ∣ (x.den : ℤ)
  · apply descentValue_valuation_log_even_of_one_lt _ hPoint
    have hNum : ¬(p : ℤ) ∣ x.num := by
      intro h
      have hN : p ∣ x.num.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr h
      have hD : p ∣ x.den := by exact_mod_cast hDiv
      have hOne : p ∣ 1 := x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hN hD
      exact hp.ne_one (Nat.dvd_one.mp hOne)
    have hNum' : (x.num : 𝓞 CubicField) ∉ P.asIdeal :=
      fun h => hNum (Int.cast_mem_ideal_iff.mp h)
    have hDen : (x.den : 𝓞 CubicField) ∈ P.asIdeal := by
      simpa only [Int.cast_natCast] using
        (Int.cast_mem_ideal_iff (I := P.asIdeal)).mpr hDiv
    rw [embed_coordinate, map_div₀, P.valuation_of_algebraMap, P.valuation_of_algebraMap,
      P.intValuation_eq_one_iff.mpr hNum']
    apply (lt_div_iff₀ (pos_of_ne_zero (P.intValuation_ne_zero _ hDen₀))).mpr
    rw [one_mul]
    exact (P.intValuation_lt_one_iff_mem _).mpr hDen
  · have hDen : (x.den : 𝓞 CubicField) ∉ P.asIdeal := by
      intro h
      exact hDiv ((Int.cast_mem_ideal_iff (I := P.asIdeal)).mp (by simpa only [Int.cast_natCast]))
    let u := descentNumerator x.num (x.den : ℤ)
    have hU : u ≠ 0 := by
      intro h
      have hVal := embed_descentNumerator x
      change algebraMap (𝓞 CubicField) CubicField u = _ at hVal
      rw [h, map_zero, map_natCast] at hVal
      have hb : (x.den : CubicField) ≠ 0 := by exact_mod_cast x.den_ne_zero
      exact shortDescentValue_ne_zero (-1267 : ℚ) 17230 x
        ((mul_eq_zero.mp hVal.symm).resolve_left hb)
    have hDenVal : P.valuation CubicField (algebraMap ℚ CubicField (x.den : ℚ)) = 1 := by
      calc
        _ = P.valuation CubicField (algebraMap (𝓞 CubicField) CubicField (x.den : 𝓞 CubicField)) := by
          simp only [map_natCast]
        _ = P.intValuation (x.den : 𝓞 CubicField) := P.valuation_of_algebraMap (K := CubicField) _
        _ = 1 := P.intValuation_eq_one_iff.mpr hDen
    have hV : P.valuation CubicField (shortDescentValue (-1267 : ℚ) 17230 x) = P.intValuation u := by
      symm
      calc
        _ = P.valuation CubicField (algebraMap (𝓞 CubicField) CubicField u) :=
          (P.valuation_of_algebraMap (K := CubicField) u).symm
        _ = P.valuation CubicField
              (algebraMap ℚ CubicField (x.den : ℚ) * shortDescentValue (-1267 : ℚ) 17230 x) :=
          congrArg (P.valuation CubicField) (embed_descentNumerator x)
        _ = _ := by rw [map_mul, hDenVal, one_mul]
    rw [hV]
    by_cases hNum : u ∈ P.asIdeal
    · rw [P.intValuation_eq_exp_neg_multiplicity hU, WithZero.log_exp]
      have hExp := numerator_multiplicity_eq_padicValNat_norm P hDiv hpMem hNum hU
      have hD : ¬p ∣ x.den := fun h => hDiv (by exact_mod_cast h)
      have hN := numerator_norm_valuation hPoint hD
      rw [hExp] at hN
      change (multiplicity P.asIdeal (Ideal.span {u}) : ℤ) = 2 * padicValRat p y at hN
      refine ⟨-padicValRat p y, ?_⟩
      rw [hN]
      ring
    · rw [P.intValuation_eq_one_iff.mpr hNum, WithZero.log_one]
      exact ⟨0, rfl⟩

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.descentValue_valuation_log_even
