-- SPDX-License-Identifier: Apache-2.0
import GoodModelEulerFactor234446
import BadModelEulerFactor234446
import FourierPrefix234446

open IsLocalRing Polynomial WeierstrassCurve

namespace LeftToSolve.BSD

/-- The computed good prime-power coefficient is the corresponding entry of
Mathlib's local Euler factor for the model of 234446.a1. -/
theorem localEulerFactor234446_apply_pow_of_good
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    [Fintype (ResidueField R)] [DecidableEq (ResidueField R)]
    (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2) (hpN : p ≠ 117223)
    (e : ResidueField R ≃+* ZMod p) (k : ℕ) :
    ((model234446Int.map (Int.castRingHom R)).baseChange K).localEulerFactor R (p ^ k) =
      FourierPrefix234446.primePowerForCurve p k := by
  have hCard : Nat.card (ResidueField R) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e.toEquiv, ZMod.card]
  have hTrace : FourierPrefix234446.primeTrace p = -∑ x : ZMod p, quadraticChar (ZMod p)
        (x * (x * (4 * x - 3) - 316) + 1156) := by
    simp only [FourierPrefix234446.primeTrace, if_neg hp₂, if_neg hpN]
    exact FourierPrefix234446.goodPrimeTrace_eq_character_sum p
  have hPoly :
      ((model234446Int.map (Int.castRingHom R)).baseChange K).localPolynomial R =
        1 - C (FourierPrefix234446.primeTrace p) * X + C (p : ℤ) * X ^ 2 := by
    rw [localPolynomial234446_eq_quadraticTrace R K p hp₂ hpN e, hTrace, map_neg,
      neg_mul, sub_neg_eq_add]
  rw [WeierstrassCurve.localEulerFactor, hCard,
    ArithmeticFunction.ofPowerSeries_apply_pow (Fact.out : Nat.Prime p).one_lt,
    WeierstrassCurve.localPowerSeries, hPoly]
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
    FourierPrefix234446.primePowerCoefficient_inv, PowerSeries.coeff_mk,
    FourierPrefix234446.primePowerForCurve, hp₂, hpN, or_self, if_false]

/-- The prime-power recurrence also gives the two multiplicative local factors. -/
theorem localEulerFactor234446_apply_pow
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K]
    (p : ℕ) [Fact p.Prime] (e : ResidueField R ≃+* ZMod p) (k : ℕ) :
    ((model234446Int.map (Int.castRingHom R)).baseChange K).localEulerFactor R (p ^ k) =
      FourierPrefix234446.primePowerForCurve p k := by
  classical
  let : Fintype (ResidueField R) := Fintype.ofEquiv (ZMod p) e.symm.toEquiv
  have hBad (a : ℤ) (hTrace : FourierPrefix234446.primeTrace p = a)
      (hPrime : p = 2 ∨ p = 117223)
      (hPoly : ((model234446Int.map (Int.castRingHom R)).baseChange K).localPolynomial R =
        1 - Polynomial.C a * Polynomial.X) :
      ((model234446Int.map (Int.castRingHom R)).baseChange K).localEulerFactor R (p ^ k) =
        FourierPrefix234446.primePowerForCurve p k := by
    have hCard : Nat.card (ResidueField R) = p := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
    rw [WeierstrassCurve.localEulerFactor, hCard,
      ArithmeticFunction.ofPowerSeries_apply_pow (Fact.out : Nat.Prime p).one_lt,
      WeierstrassCurve.localPowerSeries, hPoly, FourierPrefix234446.primePowerForCurve,
      if_pos hPrime, hTrace]
    have hInv := FourierPrefix234446.primePowerCoefficient_inv a 0
    simp only [map_zero, zero_mul, add_zero] at hInv
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, hInv, PowerSeries.coeff_mk]
  rcases eq_or_ne p 2 with rfl | hp₂
  · apply hBad (-1) (by simp [FourierPrefix234446.primeTrace]) (Or.inl rfl)
    simpa only [map_neg, Polynomial.C_1, neg_mul, one_mul, sub_neg_eq_add] using
      localPolynomial234446_at_two R K e
  rcases eq_or_ne p 117223 with rfl | hpN
  · apply hBad 1 (by simp [FourierPrefix234446.primeTrace]) (Or.inr rfl)
    simpa only [Polynomial.C_1, one_mul] using localPolynomial234446_at_117223 R K e
  exact localEulerFactor234446_apply_pow_of_good R K p hp₂ hpN e k

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.localEulerFactor234446_apply_pow_of_good
#print axioms LeftToSolve.BSD.localEulerFactor234446_apply_pow
