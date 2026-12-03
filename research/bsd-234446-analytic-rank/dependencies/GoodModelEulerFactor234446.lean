-- SPDX-License-Identifier: Apache-2.0
import GoodModelReduction
import GoodReductionTraceAudit
import Reduction234446Audit

/-!
# The odd good local Euler polynomials of 234446.a1

The trace from the explicit integral equation agrees with the trace used by
the local Euler factor in Mathlib for every odd good residue field identified
with `ZMod p`.
-/

open IsLocalRing Polynomial WeierstrassCurve

namespace LeftToSolve.BSD

private theorem affineDiscriminant_eq_fiber {F : Type*} [Field F]
    (W : WeierstrassCurve F) (x : F) :
    affineDiscriminant W x = fiberDiscriminant W.toAffine x := by
  simp only [affineDiscriminant, fiberDiscriminant, b₂, b₄, b₆]
  ring

/-- At odd good primes the Euler polynomial can be evaluated on any good integral model. -/
theorem localPolynomial_eq_good_model
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (M : WeierstrassCurve R)
    [Fintype (ResidueField R)] [DecidableEq (ResidueField R)]
    (hM : IsUnit M.Δ) (hTwo : IsUnit (2 : R)) :
    (M.baseChange K).localPolynomial R =
      1 + C (∑ x : ResidueField R, quadraticChar (ResidueField R)
        (affineDiscriminant (M.map (residue R)) x)) * X +
      C (Fintype.card (ResidueField R) : ℤ) * X ^ 2 := by
  have hOdd : ringChar (ResidueField R) ≠ 2 := by
    intro h
    have : CharP (ResidueField R) 2 := h ▸ ringChar.charP (ResidueField R)
    have hTwo' := (hTwo.map (residue R)).ne_zero
    apply hTwo'
    rw [map_ofNat]
    exact CharP.cast_eq_zero (ResidueField R) 2
  rw [localPolynomial_eq_of_goodReduction R (M.baseChange K)
    (chosenMinimal_hasGoodReduction_of_isUnit_disc M hM) hOdd]
  simp_rw [← affineDiscriminant_eq_fiber]
  rw [chosenMinimal_traceSum_eq_goodModel M hM hTwo]

private theorem quadraticChar_equiv {F G : Type*} [Field F] [Field G] [Fintype F] [Fintype G]
    [DecidableEq F] [DecidableEq G] (e : F ≃+* G) (x : F) :
    quadraticChar F x = quadraticChar G (e x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hSquare : IsSquare (e x) ↔ IsSquare x := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.map e⟩
    simpa only [e.symm_apply_apply] using h.map e.symm
  by_cases h : IsSquare x
  · rw [(quadraticChar_one_iff_isSquare hx).mpr h,
      (quadraticChar_one_iff_isSquare ((_root_.map_ne_zero e).mpr hx)).mpr (hSquare.mpr h)]
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr h,
      quadraticChar_neg_one_iff_not_isSquare.mpr (fun hx' ↦ h (hSquare.mp hx'))]

/-- For the explicit model of 234446.a1, a residue field isomorphism with
`ZMod p` gives the entire good Euler polynomial by a finite character sum. -/
theorem localPolynomial234446_eq_quadraticTrace
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    [Fintype (ResidueField R)] [DecidableEq (ResidueField R)]
    (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2) (hpN : p ≠ 117223)
    (e : ResidueField R ≃+* ZMod p) :
    ((model234446Int.map (Int.castRingHom R)).baseChange K).localPolynomial R =
      1 + C (∑ x : ZMod p, quadraticChar (ZMod p)
        (x * (x * (4 * x - 3) - 316) + 1156)) * X + C (p : ℤ) * X ^ 2 := by
  let M := model234446Int.map (Int.castRingHom R)
  have hM : IsUnit M.Δ := (residue_ne_zero_iff_isUnit _).mp fun h ↦ by
    have hD := congrArg e h
    have hElliptic := (model234446_mod_isElliptic_iff p).mpr ⟨hp₂, hpN⟩
    apply isUnit_iff_ne_zero.mp ((model234446Mod p).isElliptic_iff.mp hElliptic)
    simpa [M, model234446Mod, map_Δ, map_intCast] using hD
  have hTwo : IsUnit (2 : R) := (residue_ne_zero_iff_isUnit _).mp fun h ↦ by
    have hFor := congrArg e h
    have hDvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by
      simpa only [map_ofNat, map_zero, Nat.cast_ofNat] using hFor)
    exact hp₂ ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime p) Nat.prime_two).mp hDvd)
  have hCard : Fintype.card (ResidueField R) = p :=
    (Fintype.card_congr e.toEquiv).trans (ZMod.card p)
  have hSum : (∑ x : ResidueField R, quadraticChar (ResidueField R)
      (affineDiscriminant (M.map (residue R)) x)) =
      ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x * (4 * x - 3) - 316) + 1156) := by
    apply Fintype.sum_equiv e.toEquiv
    intro x
    rw [quadraticChar_equiv e]
    congr 1
    simp [M, model234446Int, affineDiscriminant, b₂, b₄, b₆, map_ofNat]
    ring
  rw [localPolynomial_eq_good_model R K M hM hTwo, hSum, hCard]

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.localPolynomial_eq_good_model
#print axioms LeftToSolve.BSD.localPolynomial234446_eq_quadraticTrace
