-- SPDX-License-Identifier: Apache-2.0
import ClassGroup234446
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Membership in prime ideals of the 234446.a1 descent field

For an integral generator of exponent one, a polynomial evaluated at
the generator lies in the prime over p associated to q exactly when
its reduction modulo p is divisible by q.
-/

namespace LeftToSolve.BSD.Curve234446

open Polynomial NumberField UniqueFactorizationMonoid
open scoped NumberField

theorem mem_reducedPrimeFactor_iff {p : ℕ} [Fact p.Prime]
    (Q : RingOfIntegers.monicFactorsMod reducedInteger p) (B : ℤ[X]) :
    aeval reducedInteger B ∈ ((reducedPrimeEquiv p).symm Q).val ↔
      Q.val ∣ B.map (Int.castRingHom (ZMod p)) := by
  let red := Int.castRingHom (ZMod p)
  let J : Ideal (𝓞 CubicField) := Ideal.span {(p : 𝓞 CubicField)}
  let M : Ideal ((ZMod p)[X]) := Ideal.span {(minpoly ℤ reducedInteger).map red}
  let P := ((reducedPrimeEquiv p).symm Q).val
  let S : Ideal ((ZMod p)[X]) := Ideal.span {Q.val}
  have hExp : ¬p ∣ RingOfIntegers.exponent reducedInteger := by
    rw [RingOfIntegers.exponent_eq_one_iff.mpr reducedInteger_adjoin_eq_top]
    exact fun h => (Fact.out : Nat.Prime p).ne_one (Nat.dvd_one.mp h)
  let e : ((ZMod p)[X] ⧸ M) ≃+* (𝓞 CubicField ⧸ J) :=
    RingOfIntegers.ZModXQuotSpanEquivQuotSpan hExp
  let f := e.toRingHom.comp (Ideal.Quotient.mk M)
  have hf (A : ℤ[X]) : f (A.map red) = Ideal.Quotient.mk J (aeval reducedInteger A) :=
    RingOfIntegers.ZModXQuotSpanEquivQuotSpan_mk_apply hExp A
  have hfSurj : Function.Surjective f := e.surjective.comp Ideal.Quotient.mk_surjective
  have hKer : RingHom.ker f = M := by
    rw [RingHom.ker_comp_of_injective _ e.injective, Ideal.mk_ker]
  have hMS : M ≤ S := by
    have hNZ := map_monic_ne_zero (minpoly.monic reducedInteger.isIntegral)
      (f := red)
    have hFactor : Q.val ∈ normalizedFactors ((minpoly ℤ reducedInteger).map red) :=
      Multiset.mem_toFinset.mp Q.property
    exact (Ideal.span_singleton_le_iff_mem S).mpr
      (Ideal.mem_span_singleton.mpr ((Polynomial.mem_normalizedFactors_iff hNZ).mp hFactor).2.2)
  obtain ⟨A, hA⟩ := Polynomial.map_surjective red ZMod.intCast_surjective Q.val
  have hQA : A.map red ∈ RingOfIntegers.monicFactorsMod reducedInteger p := hA ▸ Q.property
  have hEq : (⟨A.map red, hQA⟩ : RingOfIntegers.monicFactorsMod reducedInteger p) = Q :=
    Subtype.ext hA
  have hP : P = Ideal.span {(p : 𝓞 CubicField), aeval reducedInteger A} := by
    change ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hExp).symm Q).val = _
    rw [← hEq]
    exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hExp hQA
  have hJP : J ≤ P := by
    rw [hP, Ideal.span_insert]
    exact le_sup_left
  have hMap : P.map (Ideal.Quotient.mk J) = S.map f := by
    rw [hP, Ideal.span_insert, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
    rw [show S = Ideal.span {A.map red} from congrArg (fun x => Ideal.span {x}) hA.symm]
    simp only [Ideal.map_span, Set.image_singleton, hf]
  have hPcomap : (P.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = P := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hJP]
  have hScomap : (S.map f).comap f = S := by
    rw [Ideal.comap_map_of_surjective _ hfSurj, ← RingHom.ker_eq_comap_bot, hKer,
      sup_eq_left.mpr hMS]
  change aeval reducedInteger B ∈ P ↔ Q.val ∣ B.map red
  rw [← Ideal.mem_span_singleton, ← hPcomap, Ideal.mem_comap, hMap, ← hf,
    ← Ideal.mem_comap, hScomap]

/-- A polynomial Bézout identity isolates the prime over p containing the element. -/
theorem unique_reducedPrimeFactor_of_bezout {p : ℕ} [Fact p.Prime]
    (Q : RingOfIntegers.monicFactorsMod reducedInteger p) (B : ℤ[X])
    {U V : (ZMod p)[X]} {k : ℕ}
    (hBezout : U * (minpoly ℤ reducedInteger).map (Int.castRingHom (ZMod p)) +
      V * B.map (Int.castRingHom (ZMod p)) = Q.val ^ k)
    (R : RingOfIntegers.monicFactorsMod reducedInteger p)
    (hMem : aeval reducedInteger B ∈ ((reducedPrimeEquiv p).symm R).val) : R = Q := by
  let A := (minpoly ℤ reducedInteger).map (Int.castRingHom (ZMod p))
  have hA : A ≠ 0 := map_monic_ne_zero (minpoly.monic reducedInteger.isIntegral)
  have hR := (Polynomial.mem_normalizedFactors_iff hA).mp (Multiset.mem_toFinset.mp R.property)
  have hQ := (Polynomial.mem_normalizedFactors_iff hA).mp (Multiset.mem_toFinset.mp Q.property)
  have hRDvd := (mem_reducedPrimeFactor_iff R B).mp hMem
  have hPow : R.val ∣ Q.val ^ k := hBezout ▸
    dvd_add (dvd_mul_of_dvd_right hR.2.2 U) (dvd_mul_of_dvd_right hRDvd V)
  exact Subtype.ext (eq_of_monic_of_associated hR.2.1 hQ.2.1
    (hR.1.associated_of_dvd hQ.1 (hR.1.prime.dvd_of_dvd_pow hPow)))

/-- The norm valuation gives the prime ideal multiplicity when that prime is unique over p. -/
theorem principalIdeal_norm_valuation_of_unique {p : ℕ} [Fact p.Prime]
    (Q : RingOfIntegers.monicFactorsMod reducedInteger p) (B : ℤ[X])
    (hNZ : aeval reducedInteger B ≠ 0)
    (hUnique : ∀ R : RingOfIntegers.monicFactorsMod reducedInteger p,
      aeval reducedInteger B ∈ ((reducedPrimeEquiv p).symm R).val → R = Q) :
    padicValNat p (Ideal.span {aeval reducedInteger B}).absNorm =
      Q.val.natDegree * multiplicity ((reducedPrimeEquiv p).symm Q).val
        (Ideal.span {aeval reducedInteger B}) := by
  let I : Ideal (𝓞 CubicField) := Ideal.span {aeval reducedInteger B}
  let P := (reducedPrimeEquiv p).symm Q
  let n := multiplicity P.val I
  have hI : I ≠ ⊥ := by simpa [I] using hNZ
  have hNorm := norm_reducedPrimeFactor p Q
  have hPPrime : Prime P.val := Ideal.prime_of_isPrime (by
    intro h
    exact (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (hNorm.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h))) P.property.1
  obtain ⟨J, hFac⟩ := pow_multiplicity_dvd P.val I
  change I = P.val ^ n * J at hFac
  have hJ : J ≠ ⊥ := by
    intro h
    exact hI (by simp [hFac, h])
  have hNotDiv : ¬ P.val ∣ J := by
    rintro ⟨T, hT⟩
    apply ((FiniteMultiplicity.of_prime_left hPPrime hI).multiplicity_lt_iff_not_dvd
      (k := n + 1)).mp (Nat.lt_succ_self n)
    exact ⟨T, by rw [hFac, hT, pow_succ, mul_assoc]⟩
  have hNotNorm : ¬ p ∣ J.absNorm := by
    intro h
    have hpInt := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    have hDiv : (p : ℤ) ∣ (J.absNorm : ℤ) := by exact_mod_cast h
    obtain ⟨R, hR, hUnder, hRJ⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm hpInt J hDiv
    have : R.IsPrime := hR.isPrime
    have : R.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hUnder.symm⟩
    let R' := Ideal.primesOver.mk (p := Ideal.span {(p : ℤ)}) R
    let r := reducedPrimeEquiv p R'
    have hr : (reducedPrimeEquiv p).symm r = R' := (reducedPrimeEquiv p).symm_apply_apply R'
    have hRDivI : R ∣ I := hFac ▸ dvd_mul_of_dvd_right hRJ (P.val ^ n)
    have hMem : aeval reducedInteger B ∈ ((reducedPrimeEquiv p).symm r).val := by
      rw [hr]
      exact (Ideal.span_singleton_le_iff_mem R).mp (Ideal.dvd_iff_le.mp hRDivI)
    have hEq : R' = P := hr.symm.trans (congrArg (reducedPrimeEquiv p).symm (hUnique r hMem))
    have hRP : R = P.val := congrArg Subtype.val hEq
    exact hNotDiv (hRP ▸ hRJ)
  change padicValNat p I.absNorm = Q.val.natDegree * n
  rw [hFac, map_mul, map_pow, hNorm, ← pow_mul,
    padicValNat.mul (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)
      (fun h => hJ (Ideal.absNorm_eq_zero_iff.mp h)),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hNotNorm, add_zero]

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.mem_reducedPrimeFactor_iff
#print axioms LeftToSolve.BSD.Curve234446.unique_reducedPrimeFactor_of_bezout
#print axioms LeftToSolve.BSD.Curve234446.principalIdeal_norm_valuation_of_unique
