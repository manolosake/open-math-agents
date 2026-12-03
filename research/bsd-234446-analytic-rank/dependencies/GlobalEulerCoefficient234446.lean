-- SPDX-License-Identifier: Apache-2.0
import EulerProductPrimePower
import LocalEulerCoefficient234446
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The coefficients of the formal L-function of 234446.a1

The height-one primes of the ring of integers of the rationals are indexed
by rational primes. Their residue fields have the corresponding prime
cardinalities, so the individual local calculations identify every
prime-power coefficient of the formal Dirichlet series.
-/

open ArithmeticFunction IsDedekindDomain IsLocalRing NumberField WeierstrassCurve

namespace LeftToSolve.BSD

def model234446Rat : WeierstrassCurve ℚ := model234446Int.map (Int.castRingHom ℚ)

private abbrev Place := HeightOneSpectrum (𝓞 ℚ)

private noncomputable def rationalPrime (v : Place) : ℕ :=
  (Rat.HeightOneSpectrum.primesEquiv v).val

private theorem rationalPrime_prime (v : Place) : (rationalPrime v).Prime :=
  (Rat.HeightOneSpectrum.primesEquiv v).property

private theorem rationalPrime_injective : Function.Injective rationalPrime :=
  fun _ _ h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

private noncomputable def rationalResidueEquiv (v : Place) :
    ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (rationalPrime v) := by
  let : Fact (rationalPrime v).Prime := ⟨rationalPrime_prime v⟩
  exact (ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
    (PadicInt.residueField (p := rationalPrime v))

private theorem rationalResidue_card (v : Place) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = rationalPrime v := by
  let : NeZero (rationalPrime v) := ⟨(rationalPrime_prime v).ne_zero⟩
  rw [Nat.card_congr (rationalResidueEquiv v).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

private noncomputable def localSeries (v : Place) : PowerSeries ℤ :=
  (model234446Rat.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)

private theorem model234446_LFunction_eq_eulerProduct :
    model234446Rat.LFunction = eulerProduct (fun v : Place ↦ ofPowerSeries (rationalPrime v) (localSeries v)) := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  congr 1
  funext v
  rw [rationalResidue_card]
  rfl

private theorem localSeries_coeff (v : Place) (k : ℕ) :
    (localSeries v).coeff k = FourierPrefix234446.primePowerForCurve (rationalPrime v) k := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  have hModel : model234446Rat.baseChange K =
      (model234446Int.map (Int.castRingHom R)).baseChange K := by
    ext <;> simp [model234446Rat, model234446Int, baseChange, map_ofNat]
  let : CharZero K := algebraRat.charZero K
  let : Fact (rationalPrime v).Prime := ⟨rationalPrime_prime v⟩
  have h := localEulerFactor234446_apply_pow R K (rationalPrime v) (rationalResidueEquiv v) k
  rw [← hModel, WeierstrassCurve.localEulerFactor, rationalResidue_card,
    ofPowerSeries_apply_pow (rationalPrime_prime v).one_lt] at h
  simpa only [localSeries, R, K] using h

private theorem localSeries_constantCoeff (v : Place) : (localSeries v).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, localSeries_coeff]
  rfl

theorem model234446_LFunction_isMultiplicative : model234446Rat.LFunction.IsMultiplicative := by
  rw [model234446_LFunction_eq_eulerProduct]
  apply isMultiplicative_eulerProduct
  intro v
  exact isMultiplicative_ofPowerSeries_of_isPrimePow _ (rationalPrime_prime v).prime.isPrimePow
    _ (localSeries_constantCoeff v)

theorem model234446_LFunction_apply_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    model234446Rat.LFunction (p ^ k) = FourierPrefix234446.primePowerForCurve p k := by
  let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  let v := e.symm ⟨p, hp⟩
  have hv : rationalPrime v = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
  rw [← hv, model234446_LFunction_eq_eulerProduct,
    eulerProduct_ofPowerSeries_apply_pow rationalPrime rationalPrime_prime rationalPrime_injective
      localSeries localSeries_constantCoeff v k, localSeries_coeff]

/-- The first 900 positive-index coefficients of Mathlib's formal L-function
are exactly the certified integer vector. -/
theorem model234446_LFunction_prefix (n : ℕ) (hn : n < 901) :
    model234446Rat.LFunction n = FourierPrefix234446.stored[n]?.getD 0 :=
  FourierPrefix234446.multiplicative_eq_stored model234446Rat.LFunction
    model234446_LFunction_isMultiplicative
    (fun p hp _ k ↦ model234446_LFunction_apply_pow p hp k) n hn

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.model234446_LFunction_apply_pow
#print axioms LeftToSolve.BSD.model234446_LFunction_prefix
