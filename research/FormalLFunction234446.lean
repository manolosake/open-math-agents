-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Formal L-function coefficients for 234446.a1

The final theorem identifies the first 900 positive-index coefficients of
Mathlib's formal Dirichlet series with a kernel-checked vector. The proofs
cover both kinds of reduction and link the local prime-power recurrences to
the Euler product over the rationals. The arithmetic certificate provides
input to a Mellin calculation of the central second derivative.

Curve data: https://www.lmfdb.org/EllipticCurve/Q/234446a1/
-/

section

/-!
# Reduction of the minimal model of 234446.a1

The elliptic curve has Weierstrass coefficients `[1, -1, 0, -79, 289]`.
These certificates prove minimality at every finite place and verify the
tangent cones at both singular primes. They provide the arithmetic inputs to the positive sign
of the functional equation for this semistable curve. In particular that
sign forces the odd derivatives of the completed L-function to vanish.
The local root-number formula and the complex second derivative are outside
this certificate.

Curve and local data: https://www.lmfdb.org/EllipticCurve/Q/234446/a/1
-/

namespace LeftToSolve.BSD

open WeierstrassCurve

def model234446Int : WeierstrassCurve ℤ := ⟨1, -1, 0, -79, 289⟩

def model234446Mod (p : ℕ) : WeierstrassCurve (ZMod p) :=
  model234446Int.map (Int.castRingHom (ZMod p))

theorem model234446_discriminant : model234446Int.Δ = 4 * 117223 := by decide

theorem model234446_c4 : model234446Int.c₄ = 3801 := by decide

theorem model234446_invariants_coprime : IsCoprime model234446Int.c₄ model234446Int.Δ := by
  exact ⟨29113, -236, by decide⟩

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- The model remains minimal over the fraction field of any discrete valuation ring.
Its coprime invariants ensure that either `Δ` or `c₄` is a unit at the place. -/
theorem model234446_minimal (R K : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    IsMinimal R ((model234446Int.map (Int.castRingHom R)).baseChange K) := by
  let M := model234446Int.map (Int.castRingHom R)
  let W := M.baseChange K
  let P := maximalIdeal R
  let v := P.valuation K
  have hcop : IsCoprime M.c₄ M.Δ := by
    change IsCoprime (model234446Int.map _).c₄ (model234446Int.map _).Δ
    rw [map_c₄, map_Δ]
    exact model234446_invariants_coprime.map (Int.castRingHom R)
  have hunit : v W.Δ = 1 ∨ v W.c₄ = 1 := by
    have hΔ : W.Δ = algebraMap R K M.Δ := M.map_Δ _
    have hc₄ : W.c₄ = algebraMap R K M.c₄ := M.map_c₄ _
    change P.valuation K W.Δ = 1 ∨ P.valuation K W.c₄ = 1
    rw [hΔ, hc₄, valuation_eq_one_iff_notMem, valuation_eq_one_iff_notMem]
    by_contra! both
    obtain ⟨a, b, combination⟩ := hcop
    have hOne : (1 : R) ∈ P.asIdeal := by
      rw [← combination]
      exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left a both.2) (P.asIdeal.mul_mem_left b both.1)
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hOne isUnit_one)
  have hW : IsIntegral R W := ⟨M, rfl⟩
  change IsMinimal R W
  refine ⟨⟨by simpa only [one_smul] using hW, ?_⟩⟩
  intro C hC _
  simp only [one_smul]
  change (valuation_Δ_aux R (C • W)).val ≤ (valuation_Δ_aux R W).val
  rw [valuation_Δ_aux_eq_of_isIntegral R (C • W) (hW := hC),
    valuation_Δ_aux_eq_of_isIntegral R W (hW := hW)]
  change v (C • W).Δ ≤ v W.Δ
  rcases hunit with hΔ | hc₄
  · rw [hΔ]
    have hBound := (valuation_Δ_aux R (C • W)).2
    rw [valuation_Δ_aux_eq_of_isIntegral R (C • W) (hW := hC)] at hBound
    exact hBound
  · have hC₄ : v (C • W).c₄ ≤ 1 := by
      obtain ⟨U, hU⟩ := hC.integral
      change P.valuation K (C • W).c₄ ≤ 1
      rw [hU, baseChange, map_c₄]
      exact P.valuation_le_one U.c₄
    rw [variableChange_c₄, map_mul, map_pow, hc₄, mul_one] at hC₄
    have hu : v (↑(C.u⁻¹) : K) ≤ 1 := by
      by_contra! h
      exact (not_lt_of_ge hC₄) (one_lt_pow₀ h (by decide))
    rw [variableChange_Δ, map_mul, map_pow]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)

theorem prime117223 : Nat.Prime 117223 := by norm_num

theorem model234446_mod_isElliptic_iff (p : ℕ) [Fact p.Prime] :
    (model234446Mod p).IsElliptic ↔ p ≠ 2 ∧ p ≠ 117223 := by
  have hp : p.Prime := Fact.out
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  change (model234446Int.map (Int.castRingHom (ZMod p))).Δ ≠ 0 ↔ _
  rw [map_Δ, model234446_discriminant]
  change ¬ (((4 * 117223 : ℤ) : ZMod p) = 0) ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((p : ℤ) ∣ (4 : ℤ) * 117223) ↔ p ∣ 2 * 2 * 117223 := by
    norm_cast
  rw [hcast, hp.dvd_mul, hp.dvd_mul, or_self,
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two),
    (Nat.prime_dvd_prime_iff_eq hp prime117223), not_or]

private theorem translateNode {R : Type*} [CommRing R] (x₀ y₀ x y : R)
    (hF : y₀ ^ 2 + x₀ * y₀ - (x₀ ^ 3 - x₀ ^ 2 - 79 * x₀ + 289) = 0)
    (hX : y₀ - (3 * x₀ ^ 2 - 2 * x₀ - 79) = 0)
    (hY : 2 * y₀ + x₀ = 0) :
    (y + y₀) ^ 2 + (x + x₀) * (y + y₀) -
      ((x + x₀) ^ 3 - (x + x₀) ^ 2 - 79 * (x + x₀) + 289) =
    y ^ 2 + x * y - ((3 * x₀ - 1) * x ^ 2 + x ^ 3) := by
  linear_combination hF + x * hX + y * hY

/-- Translating the node at `(0, 1)` gives the nonsplit tangent cone over `𝔽₂`. -/
theorem model234446_mod_two_node (x y : ZMod 2) :
    (model234446Mod 2).toAffine.Equation x (y + 1) ↔
      y ^ 2 + x * y + x ^ 2 = x ^ 3 := by
  rw [Affine.equation_iff']
  change (y + (1 : ZMod 2)) ^ 2 + 1 * x * (y + 1) + 0 * (y + 1) -
    (x ^ 3 + (-1) * x ^ 2 + (-79) * x + 289) = 0 ↔ _
  simp only [one_mul, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]
  have h := translateNode (0 : ZMod 2) 1 x y (by decide) (by decide) (by decide)
  rw [show (y + 1) ^ 2 + x * (y + 1) - (x ^ 3 - x ^ 2 - 79 * x + 289) =
    y ^ 2 + x * y + x ^ 2 - x ^ 3 by
    calc
      _ = y ^ 2 + x * y - ((3 * (0 : ZMod 2) - 1) * x ^ 2 + x ^ 3) := by
        simpa only [add_zero] using h
      _ = _ := by ring, sub_eq_zero]

theorem model234446_mod_two_tangent_no_root (m : ZMod 2) : m ^ 2 + m + 1 ≠ 0 := by
  revert m
  decide

/-- Translating the other node exhibits both finite-field tangent lines explicitly. -/
theorem model234446_mod_117223_node (x y : ZMod 117223) :
    (model234446Mod 117223).toAffine.Equation (x + 7592) (y + 113427) ↔
      (y - 16587 * x) * (y - 100635 * x) = x ^ 3 := by
  rw [Affine.equation_iff']
  change (y + (113427 : ZMod 117223)) ^ 2 + 1 * (x + 7592) * (y + 113427) +
    0 * (y + 113427) - ((x + 7592) ^ 3 + (-1) * (x + 7592) ^ 2 +
      (-79) * (x + 7592) + 289) = 0 ↔ _
  simp only [one_mul, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]
  rw [translateNode (7592 : ZMod 117223) 113427 x y (by decide) (by decide) (by decide)]
  have hsum : (16587 : ZMod 117223) + 100635 = -1 := by decide
  have hprod : (16587 : ZMod 117223) * 100635 = -(3 * 7592 - 1) := by decide
  have h : (y - 16587 * x) * (y - 100635 * x) = y ^ 2 + x * y - (3 * 7592 - 1) * x ^ 2 := by
    linear_combination -(x * y) * hsum + x ^ 2 * hprod
  rw [h, sub_add_eq_sub_sub, sub_eq_zero]

theorem model234446_mod_117223_tangents_distinct :
    (16587 : ZMod 117223) ≠ 100635 := by decide

end LeftToSolve.BSD

end

section

/-!
# The good-reduction trace by quadratic characters

For an elliptic Weierstrass model in odd characteristic, completing the
square identifies each fiber of the affine equation with a square-root
fiber. Summing their cardinalities evaluates the point-count trace in
`WeierstrassCurve.localPolynomial`.

For 234446.a1 the quadratic-character argument is
`4 * x^3 - 3 * x^2 - 316 * x + 1156`. The companion script
`fourier_coefficients_234446.py` uses the resulting point count at good
primes.
-/

open scoped BigOperators

namespace LeftToSolve.BSD

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The discriminant of the affine equation as a quadratic in its second coordinate. -/
def fiberDiscriminant (W : WeierstrassCurve.Affine F) (x : F) : F :=
  (W.a₁ * x + W.a₃) ^ 2 + 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)

private def fiberEquiv (W : WeierstrassCurve.Affine F) (x : F) (hF : ringChar F ≠ 2) :
    {y : F // W.Equation x y} ≃ {z : F // z ^ 2 = fiberDiscriminant W x} := by
  have twoNe : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  let b := W.a₁ * x + W.a₃
  refine
    { toFun := fun ⟨y, hy⟩ ↦ ⟨2 * y + b, ?_⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨(z - b) / 2, ?_⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (by dsimp; field_simp; ring)
      right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (by dsimp; field_simp; ring) }
  · rw [WeierstrassCurve.Affine.equation_iff] at hy
    unfold fiberDiscriminant b
    linear_combination 4 * hy
  · rw [WeierstrassCurve.Affine.equation_iff]
    unfold b
    unfold fiberDiscriminant at hz
    field_simp
    linear_combination hz

private def equationSigma (W : WeierstrassCurve.Affine F) :
    {xy : F × F // W.Equation xy.1 xy.2} ≃ (Σ x : F, {y : F // W.Equation x y}) where
  toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, y, h⟩
  invFun := fun ⟨x, y, h⟩ ↦ ⟨(x, y), h⟩
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨_, _, _⟩; rfl

/-- The trace uses all affine solutions and the single point at infinity. -/
theorem goodReductionTrace_eq_neg_sum (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (hF : ringChar F ≠ 2) :
    (Fintype.card F : ℤ) + 1 - (Nat.card W.Point : ℤ) =
      -∑ x : F, quadraticChar F (fiberDiscriminant W x) := by
  classical
  have pointCount : Nat.card W.Point =
      (∑ x : F, Fintype.card {y : F // W.Equation x y}) + 1 := by
    rw [Nat.card_congr (W.pointEquiv.trans (equationSigma W).optionCongr)]
    simp [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have fiberCount (x : F) :
      (Fintype.card {y : F // W.Equation x y} : ℤ) = quadraticChar F (fiberDiscriminant W x) + 1 := by
    rw [Fintype.card_congr (fiberEquiv W x hF)]
    simpa [Fintype.card_subtype, Set.toFinset_ofPred] using
      quadraticChar_card_sqrts hF (fiberDiscriminant W x)
  rw [pointCount, Nat.cast_add, Nat.cast_sum]
  simp [fiberCount, Finset.sum_add_distrib]

end Field

/-- The good local Euler polynomial written directly in terms of the quadratic character. -/
theorem localPolynomial_eq_of_goodReduction
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    [Fintype (IsLocalRing.ResidueField R)] [DecidableEq (IsLocalRing.ResidueField R)]
    (good : (W.minimal R).HasGoodReduction R) (odd : ringChar (IsLocalRing.ResidueField R) ≠ 2) :
    W.localPolynomial R =
      1 + Polynomial.C (∑ x : IsLocalRing.ResidueField R,
        quadraticChar _ (fiberDiscriminant ((W.minimal R).reduction R).toAffine x)) *
        Polynomial.X + Polynomial.C (Fintype.card (IsLocalRing.ResidueField R) : ℤ) *
        Polynomial.X ^ 2 := by
  have : ((W.minimal R).reduction R).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp good
  have trace := goodReductionTrace_eq_neg_sum ((W.minimal R).reduction R).toAffine odd
  unfold WeierstrassCurve.localPolynomial
  rw [if_pos good, Nat.card_eq_fintype_card, trace, map_neg, neg_mul, sub_neg_eq_add]

/-- The discriminant used by the independent coefficient computation for 234446.a1. -/
theorem fiberDiscriminant_234446 {F : Type*} [Field F] (x : F) :
    fiberDiscriminant (⟨1, -1, 0, -79, 289⟩ : WeierstrassCurve.Affine F) x =
      x * (x * (4 * x - 3) - 316) + 1156 := by
  unfold fiberDiscriminant
  change (1 * x + 0) ^ 2 + 4 * (x ^ 3 + -1 * x ^ 2 + -79 * x + 289) = _
  ring

end LeftToSolve.BSD

end

section

/-!
# Transport of the affine discriminant at an odd good prime

The discriminant of a fiber is a cubic in the first coordinate. A change of
Weierstrass model rescales the cubic by a square and permutes the first
coordinates. The first-coordinate shift is integral when 2 is a unit and
the scale and both models are integral. The cubic relation for `b₆` gives
the monic polynomial for the shift even in residue characteristic three.
-/

open scoped BigOperators Polynomial
open WeierstrassCurve

namespace LeftToSolve.BSD

def affineDiscriminant {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

theorem affineDiscriminant_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (C : VariableChange F) (x : F) :
    affineDiscriminant (C • W) x = (↑C.u⁻¹ : F) ^ 6 *
      affineDiscriminant W ((C.u : F) ^ 2 * x + C.r) := by
  simp only [affineDiscriminant, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp [C.u.ne_zero]
  ring

/-- An affine change of the argument and a sixth-power rescaling preserve the trace sum. -/
theorem quadraticChar_sum_eq_of_affine_change {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {D₀ D₁ : F → F} (u : Fˣ) (r : F)
    (hD : ∀ x, D₁ x = (↑u⁻¹ : F) ^ 6 * D₀ ((u : F) ^ 2 * x + r)) :
    (∑ x : F, quadraticChar F (D₁ x)) = ∑ x : F, quadraticChar F (D₀ x) := by
  let e : F ≃ F :=
    { toFun := fun x ↦ (u : F) ^ 2 * x + r
      invFun := fun y ↦ (y - r) / (u : F) ^ 2
      left_inv := fun x ↦ by field_simp [u.ne_zero]; ring
      right_inv := fun x ↦ by field_simp [u.ne_zero]; ring }
  apply Fintype.sum_equiv e
  intro x
  have hSquare : quadraticChar F ((↑u⁻¹ : F) ^ 6) = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul]
    exact quadraticChar_sq_one' (pow_ne_zero _ u⁻¹.ne_zero)
  rw [hD, map_mul, hSquare, one_mul]
  rfl

/-- The translation parameter in the first coordinate satisfies a monic cubic
when both models and the scaling factor are integral and 2 is invertible. -/
theorem integral_x_shift_of_b6 {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (M N : WeierstrassCurve R) (C : VariableChange K)
    (hChange : C • M.baseChange K = N.baseChange K)
    {u : R} (hu : algebraMap R K u = (C.u : K)) (hTwo : IsUnit (2 : R)) :
    IsIntegral R C.r := by
  let d : R := ↑((hTwo.unit ^ 2)⁻¹)
  have hFour : d * 4 = (1 : R) := by
    have hu4 : (↑(hTwo.unit ^ 2) : R) = 4 := by
      rw [Units.val_pow_eq_pow_val, hTwo.unit_spec]
      norm_num
    rw [← hu4]
    exact (hTwo.unit ^ 2).inv_mul
  let P : R[X] := Polynomial.X ^ 3 + Polynomial.C (d * M.b₂) * Polynomial.X ^ 2 +
    Polynomial.C (d * (2 * M.b₄)) * Polynomial.X + Polynomial.C (d * (M.b₆ - u ^ 6 * N.b₆))
  refine ⟨P, ?_, ?_⟩
  · unfold P
    monicity!
  have hFourK : (algebraMap R K d) * 4 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap R K) hFour
  have hb := variableChange_b₆ (M.baseChange K) C
  rw [hChange] at hb
  simp only [baseChange, map_b₂, map_b₄, map_b₆, Units.val_inv_eq_inv_val, ← hu] at hb
  have hb' : (algebraMap R K u) ^ 6 * algebraMap R K N.b₆ = algebraMap R K M.b₆ +
      2 * C.r * algebraMap R K M.b₄ + C.r ^ 2 * algebraMap R K M.b₂ + 4 * C.r ^ 3 := by
    rw [hb]
    field_simp [show algebraMap R K u ≠ 0 by rw [hu]; exact C.u.ne_zero]
  change Polynomial.aeval C.r P = 0
  simp only [P, map_add, map_mul, map_sub, map_pow, map_ofNat, Polynomial.aeval_X,
    Polynomial.aeval_C]
  linear_combination -(algebraMap R K d) * hb' - C.r ^ 3 * hFourK

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- A model with unit discriminant forces the chosen minimal model to have good reduction. -/
theorem chosenMinimal_hasGoodReduction_of_isUnit_disc {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (M : WeierstrassCurve R) (hM : IsUnit M.Δ) :
    ((M.baseChange K).minimal R).HasGoodReduction R := by
  let W := M.baseChange K
  let W₀ := W.minimal R
  let C := (W.exists_isMinimal R).choose
  have hC : C • W = W₀ := rfl
  have hInv : C⁻¹ • W₀ = W := by rw [← hC, inv_smul_smul]
  let : W.IsIntegral R := ⟨M, rfl⟩
  have hVal : (valuation_Δ_aux R W).val = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral R W]
    rw [show W.Δ = algebraMap R K M.Δ from M.map_Δ _,
      valuation_eq_one_iff_notMem]
    exact IsLocalRing.notMem_maximalIdeal.mpr hM
  have hIntInv : (C⁻¹ • W₀).IsIntegral R := by rwa [hInv]
  have hCompare : valuation_Δ_aux R ((1 : VariableChange K) • W₀) ≤
      valuation_Δ_aux R (C⁻¹ • W₀) := by
    change (valuation_Δ_aux R ((1 : VariableChange K) • W₀)).val ≤
      (valuation_Δ_aux R (C⁻¹ • W₀)).val
    rw [one_smul, hInv, hVal]
    exact (valuation_Δ_aux R W₀).property
  have hMax := (IsMinimal.val_Δ_maximal (R := R) (W := W₀)).2 hIntInv hCompare
  have hEq : (valuation_Δ_aux R W₀).val = 1 := by
    refine le_antisymm (valuation_Δ_aux R W₀).property ?_
    change (valuation_Δ_aux R (C⁻¹ • W₀)).val ≤
      (valuation_Δ_aux R ((1 : VariableChange K) • W₀)).val at hMax
    rwa [hInv, one_smul, hVal] at hMax
  rw [valuation_Δ_aux_eq_of_isIntegral R W₀] at hEq
  exact ⟨hEq⟩

private theorem algebraMap_inverse_unit {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (u : Rˣ) :
    algebraMap R K (↑u⁻¹ : R) = (algebraMap R K (u : R))⁻¹ :=
  Units.val_inv_eq_inv_val (Units.map (algebraMap R K).toMonoidHom u)

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- For two good models the first-coordinate part of the change descends to the
base ring when 2 is a unit. -/
theorem xChange_lifts_of_isUnit_disc {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M N : WeierstrassCurve R) (C : VariableChange K)
    (hChange : C • M.baseChange K = N.baseChange K) (hM : IsUnit M.Δ) (hN : IsUnit N.Δ)
    (hTwo : IsUnit (2 : R)) :
    ∃ u : Rˣ, ∃ r : R, algebraMap R K (u : R) = (C.u : K) ∧ algebraMap R K r = C.r := by
  have hΔ := variableChange_Δ (M.baseChange K) C
  rw [hChange] at hΔ
  simp only [baseChange, map_Δ, Units.val_inv_eq_inv_val] at hΔ
  have hΔN : algebraMap R K N.Δ ≠ 0 := (hN.map (algebraMap R K)).ne_zero
  have hPow : (C.u : K) ^ 12 = algebraMap R K (M.Δ * (↑hN.unit⁻¹ : R)) := by
    rw [map_mul, algebraMap_inverse_unit, hN.unit_spec, hΔ]
    field_simp [C.u.ne_zero, (hM.map (algebraMap R K)).ne_zero]
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (K := K) (x := (C.u : K)) (by decide : 0 < (12 : ℕ))
    (by rw [hPow]; exact isIntegral_algebraMap)
  have hAPow : a ^ 12 = M.Δ * (↑hN.unit⁻¹ : R) := by
    apply IsFractionRing.injective R K
    rw [map_pow, ha, hPow]
  have hA : IsUnit a := (isUnit_pow_iff (by decide : (12 : ℕ) ≠ 0)).mp <| by
    rw [hAPow]
    exact hM.mul (Units.isUnit _)
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral <|
    integral_x_shift_of_b6 M N C hChange ha hTwo
  exact ⟨hA.unit, r, by simpa only [hA.unit_spec] using ha, hr⟩

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum IsLocalRing in
/-- The selected minimal model has the same trace sum as the given good model
over the residue field of odd characteristic. -/
theorem chosenMinimal_traceSum_eq_goodModel {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (M : WeierstrassCurve R)
    [Fintype (ResidueField R)] [DecidableEq (ResidueField R)]
    (hM : IsUnit M.Δ) (hTwo : IsUnit (2 : R)) :
    (∑ x : ResidueField R, quadraticChar (ResidueField R)
      (affineDiscriminant (((M.baseChange K).minimal R).reduction R) x)) =
      ∑ x : ResidueField R, quadraticChar (ResidueField R) (affineDiscriminant (M.map (residue R)) x) := by
  let W := M.baseChange K
  let W₀ := W.minimal R
  let N := integralModel R W₀
  let C := (W.exists_isMinimal R).choose
  have hChange : C • W = N.baseChange K := (baseChange_integralModel_eq R W₀).symm
  have hGood := chosenMinimal_hasGoodReduction_of_isUnit_disc (K := K) M hM
  have hN : IsUnit N.Δ := by
    have hv := hGood.goodReduction
    change (IsDiscreteValuationRing.maximalIdeal R).valuation K W₀.Δ = 1 at hv
    rw [← integralModel_Δ_eq R W₀, valuation_eq_one_iff_notMem] at hv
    exact IsLocalRing.notMem_maximalIdeal.mp hv
  obtain ⟨u, r, hu, hr⟩ := xChange_lifts_of_isUnit_disc M N C hChange hM hN hTwo
  have hFormula (x : R) : affineDiscriminant N x =
      (↑u⁻¹ : R) ^ 6 * affineDiscriminant M ((u : R) ^ 2 * x + r) := by
    apply IsFractionRing.injective R K
    have h := affineDiscriminant_variableChange W C (algebraMap R K x)
    rw [hChange] at h
    simp only [affineDiscriminant, W, baseChange, map_b₂, map_b₄, map_b₆, map_add,
      map_mul, map_pow, map_ofNat, algebraMap_inverse_unit, hu, hr,
      Units.val_inv_eq_inv_val] at h ⊢
    exact h
  let u₀ := Units.map (residue R).toMonoidHom u
  refine quadraticChar_sum_eq_of_affine_change u₀ (residue R r) fun x ↦ ?_
  obtain ⟨y, rfl⟩ := residue_surjective (R := R) x
  have h := congrArg (residue R) (hFormula y)
  have hu₀ : ((u₀ : (ResidueField R)ˣ) : ResidueField R) = residue R (u : R) := rfl
  have hu₁ : (↑u₀⁻¹ : ResidueField R) = residue R (↑u⁻¹ : R) := rfl
  simpa only [reduction, N, W₀, W, affineDiscriminant, map_b₂, map_b₄, map_b₆, map_add,
    map_mul, map_pow, map_ofNat, hu₀, hu₁] using h

end LeftToSolve.BSD

end

section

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

end

section

/-!
# Integral changes between minimal Weierstrass models

The valuation of the discriminant determines the valuation of the scale.
The relations for `b₆` and `b₈` give complementary monic equations for the
first translation parameter, including in residue characteristic two.
-/

open scoped Polynomial
open WeierstrassCurve

namespace LeftToSolve.BSD

section Integral

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable (M N : WeierstrassCurve R) (C : VariableChange K)
variable (hC : C • M.baseChange K = N.baseChange K)
variable {u : Rˣ} (hu : algebraMap R K (u : R) = (C.u : K))

include hC hu

private theorem integral_x_shift_of_b8 (hThree : IsUnit (3 : R)) :
    IsIntegral R C.r := by
  let d : R := ↑hThree.unit⁻¹
  have hd : d * 3 = 1 := by
    rw [← hThree.unit_spec]
    exact hThree.unit.inv_mul
  have hdK : algebraMap R K d * 3 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap R K) hd
  let P : R[X] := Polynomial.X ^ 4 + Polynomial.C (d * M.b₂) * Polynomial.X ^ 3 +
    Polynomial.C M.b₄ * Polynomial.X ^ 2 + Polynomial.C M.b₆ * Polynomial.X +
    Polynomial.C (d * (M.b₈ - (u : R) ^ 8 * N.b₈))
  refine ⟨P, ?_, ?_⟩
  · unfold P
    monicity!
  have h := variableChange_b₈ (M.baseChange K) C
  rw [hC] at h
  simp only [baseChange, map_b₂, map_b₄, map_b₆, map_b₈, Units.val_inv_eq_inv_val, ← hu] at h
  have hb : (algebraMap R K (u : R)) ^ 8 * algebraMap R K N.b₈ = algebraMap R K M.b₈ +
      3 * C.r * algebraMap R K M.b₆ + 3 * C.r ^ 2 * algebraMap R K M.b₄ +
      C.r ^ 3 * algebraMap R K M.b₂ + 3 * C.r ^ 4 := by
    rw [h]
    field_simp [show algebraMap R K (u : R) ≠ 0 by rw [hu]; exact C.u.ne_zero]
  change Polynomial.aeval C.r P = 0
  simp only [P, map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  linear_combination -(algebraMap R K d) * hb -
    (C.r ^ 4 + algebraMap R K M.b₄ * C.r ^ 2 + algebraMap R K M.b₆ * C.r) * hdK

private theorem integral_y_linear_shift {r : R} (hr : algebraMap R K r = C.r) :
    IsIntegral R C.s := by
  let P : R[X] := Polynomial.X ^ 2 + Polynomial.C M.a₁ * Polynomial.X +
    Polynomial.C ((u : R) ^ 2 * N.a₂ - M.a₂ - 3 * r)
  refine ⟨P, ?_, ?_⟩
  · unfold P
    monicity!
  have h := variableChange_a₂ (M.baseChange K) C
  rw [hC] at h
  simp only [baseChange, map_a₂, map_a₁, Units.val_inv_eq_inv_val, ← hu] at h
  have ha : (algebraMap R K (u : R)) ^ 2 * algebraMap R K N.a₂ =
      algebraMap R K M.a₂ - C.s * algebraMap R K M.a₁ + 3 * C.r - C.s ^ 2 := by
    rw [h]
    field_simp [show algebraMap R K (u : R) ≠ 0 by rw [hu]; exact C.u.ne_zero]
  change Polynomial.aeval C.s P = 0
  simp only [P, map_add, map_mul, map_sub, map_pow, map_ofNat, Polynomial.aeval_X,
    Polynomial.aeval_C, hr]
  linear_combination ha

private theorem integral_y_constant_shift {r : R} (hr : algebraMap R K r = C.r) :
    IsIntegral R C.t := by
  let P : R[X] := Polynomial.X ^ 2 + Polynomial.C (M.a₃ + r * M.a₁) * Polynomial.X +
    Polynomial.C ((u : R) ^ 6 * N.a₆ - (M.a₆ + r * M.a₄ + r ^ 2 * M.a₂ + r ^ 3))
  refine ⟨P, ?_, ?_⟩
  · unfold P
    monicity!
  have h := variableChange_a₆ (M.baseChange K) C
  rw [hC] at h
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    Units.val_inv_eq_inv_val, ← hu] at h
  have ha : (algebraMap R K (u : R)) ^ 6 * algebraMap R K N.a₆ =
      algebraMap R K M.a₆ + C.r * algebraMap R K M.a₄ + C.r ^ 2 * algebraMap R K M.a₂ +
      C.r ^ 3 - C.t * algebraMap R K M.a₃ - C.t ^ 2 -
      C.r * C.t * algebraMap R K M.a₁ := by
    rw [h]
    field_simp [show algebraMap R K (u : R) ≠ 0 by rw [hu]; exact C.u.ne_zero]
  change Polynomial.aeval C.t P = 0
  simp only [P, map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, hr]
  linear_combination ha

end Integral

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- Two integral models with the same nonzero discriminant valuation are related
by an integral coordinate change whenever they are related over the fraction field. -/
theorem integralChange_of_equal_discriminant_valuation {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (M N : WeierstrassCurve R) (C : VariableChange K)
    (hC : C • M.baseChange K = N.baseChange K)
    (hΔ : (M.baseChange K).Δ ≠ 0)
    (hVal : (maximalIdeal R).valuation K (M.baseChange K).Δ =
      (maximalIdeal R).valuation K (N.baseChange K).Δ) :
    ∃ C₀ : VariableChange R, C₀.baseChange K = C ∧ C₀ • M = N := by
  let v := (maximalIdeal R).valuation K
  have hPow : v (↑C.u⁻¹ : K) ^ 12 = 1 := by
    have h := variableChange_Δ (M.baseChange K) C
    rw [hC] at h
    rw [h, map_mul, map_pow] at hVal
    exact (mul_right_cancel₀ ((Valuation.ne_zero_iff _).mpr hΔ)
      (hVal.symm.trans (one_mul _).symm))
  have hInv : v (↑C.u⁻¹ : K) = 1 := by
    rcases lt_trichotomy (v (↑C.u⁻¹ : K)) 1 with h | h | h
    · have := pow_lt_one₀ (zero_le : 0 ≤ v (↑C.u⁻¹ : K)) h (by decide : 12 ≠ 0)
      rw [hPow] at this
      exact (lt_irrefl _ this).elim
    · exact h
    · have := one_lt_pow₀ h (by decide : 12 ≠ 0)
      rw [hPow] at this
      exact (lt_irrefl _ this).elim
  have hUnit : (C.u : K) ∈ MonoidHom.mker v := by
    change v (C.u : K) = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at hInv
    exact hInv
  rw [show v = (maximalIdeal R).valuation K from rfl, mker_valuation_eq_isUnitSubmonoid] at hUnit
  obtain ⟨a, ha, haC⟩ := hUnit
  have ha' : IsUnit a := ha
  let u : Rˣ := IsUnit.unit ha'
  have hu : algebraMap R K (u : R) = (C.u : K) := by
    unfold u
    rw [IsUnit.unit_spec]
    exact haC
  have hr : IsIntegral R C.r := by
    by_cases hTwo : IsUnit (2 : R)
    · exact integral_x_shift_of_b6 M N C hC hu hTwo
    · have hTwo₀ : IsLocalRing.residue R (2 : R) = 0 := by
        by_contra h
        exact hTwo ((IsLocalRing.residue_ne_zero_iff_isUnit (2 : R)).mp h)
      have hThree : IsUnit (3 : R) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp <| by
        rw [show (3 : R) = 2 + 1 by norm_num, map_add, hTwo₀, map_one, zero_add]
        exact one_ne_zero
      exact integral_x_shift_of_b8 M N C hC hu hThree
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hr
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (integral_y_linear_shift M N C hC hu hr)
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (integral_y_constant_shift M N C hC hu hr)
  let C₀ : VariableChange R := ⟨u, r, s, t⟩
  have hLift : C₀.baseChange K = C := by
    apply VariableChange.ext
    · exact Units.ext hu
    · exact hr
    · exact hs
    · exact ht
  refine ⟨C₀, hLift, ?_⟩
  apply map_injective (IsFractionRing.injective R K)
  change (C₀ • M).map (algebraMap R K) = N.map (algebraMap R K)
  rw [← map_variableChange]
  change C₀.baseChange K • M.baseChange K = N.baseChange K
  rwa [hLift]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- The chosen minimal equation has a reduction isomorphic to that of the given
minimal integral equation. -/
theorem chosenMinimal_integralChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M : WeierstrassCurve R) [IsMinimal R (M.baseChange K)] (hΔ : (M.baseChange K).Δ ≠ 0) :
    ∃ C₀ : VariableChange R, C₀ • M = ((M.baseChange K).minimal R).integralModel R := by
  let W := M.baseChange K
  let W₀ := W.minimal R
  let C := (W.exists_isMinimal R).choose
  have hC : C • W = W₀ := rfl
  have hInv : C⁻¹ • W₀ = W := by rw [← hC, inv_smul_smul]
  have hInt : IsIntegral R (C • W) := hC ▸ inferInstanceAs (IsIntegral R W₀)
  have hIntInv : IsIntegral R (C⁻¹ • W₀) := hInv ▸ inferInstanceAs (IsIntegral R W)
  let a := valuation_Δ_aux R W
  let b := valuation_Δ_aux R W₀
  have hAB : a = b := by
    rcases le_total a b with h | h
    · have h' : valuation_Δ_aux R ((1 : VariableChange K) • W) ≤
          valuation_Δ_aux R (C • W) := by simpa only [one_smul, hC] using h
      have hBA := (IsMinimal.val_Δ_maximal (R := R) (W := W)).2 hInt h'
      exact le_antisymm h (by simpa only [one_smul, hC] using hBA)
    · have h' : valuation_Δ_aux R ((1 : VariableChange K) • W₀) ≤
          valuation_Δ_aux R (C⁻¹ • W₀) := by simpa only [one_smul, hInv] using h
      have hAB := (IsMinimal.val_Δ_maximal (R := R) (W := W₀)).2 hIntInv h'
      exact le_antisymm (by simpa only [one_smul, hInv] using hAB) h
  have hVal := congrArg Subtype.val hAB
  simp only [a, b, valuation_Δ_aux_eq_of_isIntegral] at hVal
  let N := W₀.integralModel R
  have hN : N.baseChange K = W₀ := baseChange_integralModel_eq R W₀
  obtain ⟨C₀, _, hModel⟩ := integralChange_of_equal_discriminant_valuation M N C
    (hC.trans hN.symm) hΔ (by rw [hN]; exact hVal)
  exact ⟨C₀, hModel⟩

end LeftToSolve.BSD

end

section

/-!
# The two multiplicative local Euler polynomials of 234446.a1

The splitting condition in Mathlib uses the tangent polynomial of the chosen
minimal model. The integral coordinate change allows this condition to be
evaluated on the given model over each of the two residue fields.
-/

open IsLocalRing Polynomial WeierstrassCurve

namespace LeftToSolve.BSD

private noncomputable def tangentPolynomial {R : Type*} [CommRing R] (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private theorem tangentPolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) (f : R →+* S) :
    tangentPolynomial (W.map f) = (tangentPolynomial W).map f := by
  simp [tangentPolynomial, map_ofNat]

private theorem tangentPolynomial_degree {F : Type*} [Field F] (W : WeierstrassCurve F)
    (h₄ : W.c₄ ≠ 0) : (tangentPolynomial W).degree = 2 := by
  rw [tangentPolynomial, sub_eq_add_neg, ← Polynomial.C_neg]
  exact degree_quadratic h₄

private theorem tangentPolynomial_splits_iff {F : Type*} [Field F] (W : WeierstrassCurve F)
    (h₄ : W.c₄ ≠ 0) :
    (tangentPolynomial W).Splits ↔ ∃ x, (tangentPolynomial W).eval x = 0 := by
  have degree := tangentPolynomial_degree W h₄
  exact ⟨fun h ↦ h.exists_eval_eq_zero (degree.trans_ne (by decide)),
    fun ⟨x, hx⟩ ↦ Splits.of_degree_eq_two degree hx⟩

private theorem tangentPolynomial_eval_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (D : VariableChange F) (x : F) :
    (tangentPolynomial (D • W)).eval x = (↑D.u⁻¹ : F) ^ 6 *
      (tangentPolynomial W).eval ((D.u : F) * x + D.s) := by
  simp only [tangentPolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  unfold c₄
  field_simp [D.u.ne_zero]
  ring

private theorem tangentPolynomial_splits_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (D : VariableChange F) (h₄ : W.c₄ ≠ 0) :
    (tangentPolynomial (D • W)).Splits ↔ (tangentPolynomial W).Splits := by
  have h₄' : (D • W).c₄ ≠ 0 := by
    rw [variableChange_c₄]
    exact mul_ne_zero (pow_ne_zero _ D.u⁻¹.ne_zero) h₄
  rw [tangentPolynomial_splits_iff _ h₄', tangentPolynomial_splits_iff _ h₄]
  constructor
  · rintro ⟨x, hx⟩
    rw [tangentPolynomial_eval_variableChange] at hx
    exact ⟨_, (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ D.u⁻¹.ne_zero)⟩
  · rintro ⟨x, hx⟩
    refine ⟨(x - D.s) / (D.u : F), ?_⟩
    rw [tangentPolynomial_eval_variableChange,
      show (D.u : F) * ((x - D.s) / (D.u : F)) + D.s = x by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ D.u.ne_zero, sub_add_cancel], hx, mul_zero]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
private theorem localPolynomial_eq_of_multiplicative_model {R K : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (M : WeierstrassCurve R)
    [IsMinimal R (M.baseChange K)] (hΔ : (M.baseChange K).Δ ≠ 0)
    (hΔ₀ : residue R M.Δ = 0) (h₄ : residue R M.c₄ ≠ 0) :
    letI := Classical.propDecidable
    (M.baseChange K).localPolynomial R =
      if (tangentPolynomial (M.map (residue R))).Splits then 1 - X else 1 + X := by
  classical
  let W := M.baseChange K
  let W₀ := W.minimal R
  let N := W₀.integralModel R
  obtain ⟨D, hD⟩ := chosenMinimal_integralChange M hΔ
  change D • M = N at hD
  have hΔ₀' : residue R N.Δ = 0 := by
    rw [← hD, variableChange_Δ, map_mul, hΔ₀, mul_zero]
  have h₄' : residue R N.c₄ ≠ 0 := by
    rw [← hD, variableChange_c₄, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (D.u⁻¹.isUnit.map (residue R)).ne_zero) h₄
  have hMult : W₀.HasMultiplicativeReduction R := by
    refine ⟨?_, ?_⟩
    · rw [← integralModel_Δ_eq R W₀, valuation_lt_one_iff_mem]
      exact (residue_eq_zero_iff N.Δ).mp hΔ₀'
    · rw [← integralModel_c₄_eq R W₀, valuation_eq_one_iff_notMem]
      exact fun h ↦ h₄' ((residue_eq_zero_iff N.c₄).mpr h)
  have hSplit : W₀.HasSplitMultiplicativeReduction R ↔
      (tangentPolynomial (M.map (residue R))).Splits := by
    have hSlope : ((tangentPolynomial N).map (residue R)).Splits ↔
        (tangentPolynomial (M.map (residue R))).Splits := by
      rw [← tangentPolynomial_map, ← hD, ← map_variableChange]
      exact tangentPolynomial_splits_variableChange _ _ (by simpa only [map_c₄] using h₄)
    rw [hasSplitMultiplicativeReduction_iff]
    exact ⟨fun ⟨_, h⟩ ↦ hSlope.mp h, fun h ↦ ⟨hMult, hSlope.mpr h⟩⟩
  unfold WeierstrassCurve.localPolynomial
  change (if W₀.HasGoodReduction R then _ else
    if W₀.HasSplitMultiplicativeReduction R then _ else
    if W₀.HasMultiplicativeReduction R then _ else _) = _
  simp only [hMult.not_hasGoodReduction, hMult, if_false, if_true]
  rw [hSplit]

private theorem localPolynomial234446_eq_of_bad_prime
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K] (p : ℕ) [Fact p.Prime]
    (e : ResidueField R ≃+* ZMod p)
    (hΔ₀ : (model234446Mod p).Δ = 0) (h₄ : (model234446Mod p).c₄ ≠ 0) :
    letI := Classical.propDecidable
    ((model234446Int.map (Int.castRingHom R)).baseChange K).localPolynomial R =
      if (tangentPolynomial (model234446Mod p)).Splits then 1 - X else 1 + X := by
  classical
  let M := model234446Int.map (Int.castRingHom R)
  let : IsMinimal R (M.baseChange K) := model234446_minimal R K
  have hΔ : (M.baseChange K).Δ ≠ 0 := by
    simp only [M, baseChange, map_Δ, model234446_discriminant]
    change (algebraMap R K) ((4 * 117223 : ℤ) : R) ≠ 0
    rw [map_intCast]
    norm_num
  have hModel : (M.map (residue R)).map e.toRingHom = model234446Mod p := by
    ext <;> simp [M, model234446Int, model234446Mod, map_ofNat]
  have hΔ₀' : residue R M.Δ = 0 := by
    rw [← hModel, map_Δ, map_Δ] at hΔ₀
    exact e.injective (hΔ₀.trans e.map_zero.symm)
  have h₄' : residue R M.c₄ ≠ 0 := by
    intro h
    apply h₄
    rw [← hModel, map_c₄, map_c₄, h, map_zero]
  have hMap : (tangentPolynomial (M.map (residue R))).map e.toRingHom =
      tangentPolynomial (model234446Mod p) := by rw [← tangentPolynomial_map, hModel]
  have hSplit : (tangentPolynomial (M.map (residue R))).Splits ↔
      (tangentPolynomial (model234446Mod p)).Splits := by
    rw [← hMap]
    exact ⟨fun h ↦ h.map e.toRingHom, fun h ↦
      h.of_splits_map e.toRingHom (fun y _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩)⟩
  rw [localPolynomial_eq_of_multiplicative_model M hΔ hΔ₀' h₄', hSplit]

/-- At the nonsplit multiplicative prime 2, the local polynomial is `1 + X`. -/
theorem localPolynomial234446_at_two
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K] (e : ResidueField R ≃+* ZMod 2) :
    ((model234446Int.map (Int.castRingHom R)).baseChange K).localPolynomial R = 1 + X := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h₄ : (model234446Mod 2).c₄ ≠ 0 := by decide
  have hSplit : ¬ (tangentPolynomial (model234446Mod 2)).Splits := by
    rw [tangentPolynomial_splits_iff _ h₄]
    rintro ⟨x, hx⟩
    simp only [tangentPolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    fin_cases x <;> exact (by decide : ¬ (_ : ZMod 2) = 0) hx
  rw [localPolynomial234446_eq_of_bad_prime R K 2 e (by decide) h₄, if_neg hSplit]

/-- At the split multiplicative prime 117223, the local polynomial is `1 - X`. -/
theorem localPolynomial234446_at_117223
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CharZero K] (e : ResidueField R ≃+* ZMod 117223) :
    ((model234446Int.map (Int.castRingHom R)).baseChange K).localPolynomial R = 1 - X := by
  let : Fact (Nat.Prime 117223) := ⟨prime117223⟩
  have h₄ : (model234446Mod 117223).c₄ ≠ 0 := by decide
  have hSplit : (tangentPolynomial (model234446Mod 117223)).Splits := by
    rw [tangentPolynomial_splits_iff _ h₄]
    refine ⟨16587, ?_⟩
    simp only [tangentPolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    decide
  rw [localPolynomial234446_eq_of_bad_prime R K 117223 e (by decide) h₄, if_pos hSplit]

end LeftToSolve.BSD

end

section

/-!
# Prime-power coefficients of an Euler product

When the bases are distinct rational primes and the constant coefficients
are one, a coefficient at a prime power comes from its single local factor.
-/

open ArithmeticFunction Filter

namespace LeftToSolve.BSD

variable {ι A : Type*} [CommSemiring A]

private theorem mul_localFactor_apply_of_ne
    (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hInjective : Function.Injective q)
    (F : ι → PowerSeries A) (hConst : ∀ i, (F i).constantCoeff = 1)
    (i j : ι) (hij : j ≠ i) (g : ArithmeticFunction A) (k : ℕ) :
    (g * ofPowerSeries (q j) (F j)) (q i ^ k) = g (q i ^ k) := by
  classical
  have hPos : q i ^ k ≠ 0 := pow_ne_zero _ (hq i).ne_zero
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (q i ^ k, 1)]
  · simp [hConst]
  · intro ab hab hne
    have hp := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hOne : ab.2 ≠ 1 := by
      intro h
      exact hne (Prod.ext (by simpa only [h, mul_one] using hp) h)
    have hPow : ¬ ∃ s, q j ^ s = ab.2 := by
      rintro ⟨s, hs⟩
      have hs₀ : s ≠ 0 := by
        rintro rfl
        exact hOne (by simpa only [pow_zero] using hs.symm)
      have hd : q j ∣ q i ^ k := by
        refine (dvd_pow_self (q j) hs₀).trans (hs ▸ ?_)
        exact ⟨ab.1, hp.symm.trans (Nat.mul_comm _ _)⟩
      exact hij (hInjective ((Nat.prime_dvd_prime_iff_eq (hq j) (hq i)).mp
        ((hq j).prime.dvd_of_dvd_pow hd)))
    rw [ofPowerSeries_apply (hq j).one_lt, Function.extend_apply', Pi.zero_apply, mul_zero]
    exact hPow
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hPos⟩)).elim

private theorem partialEulerProduct_apply_pow
    (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hInjective : Function.Injective q)
    (F : ι → PowerSeries A) (hConst : ∀ i, (F i).constantCoeff = 1)
    (i : ι) (k : ℕ) (s : Finset ι) (hi : i ∈ s) :
    (∏ j ∈ s, ofPowerSeries (q j) (F j)) (q i ^ k) = (F i).coeff k := by
  classical
  have hRest (t : Finset ι) (ht : i ∉ t) (g : ArithmeticFunction A) :
      (g * ∏ j ∈ t, ofPowerSeries (q j) (F j)) (q i ^ k) = g (q i ^ k) := by
    induction t using Finset.induction_on generalizing g with
    | empty => simp
    | insert j t hj ih =>
      have hji : j ≠ i := by
        intro h
        exact ht (Finset.mem_insert.mpr (Or.inl h.symm))
      have ht₀ : i ∉ t := fun h ↦ ht (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hj, ← mul_assoc, ih ht₀]
      exact mul_localFactor_apply_of_ne q hq hInjective F hConst i j hji g k
  rw [← Finset.mul_prod_erase s _ hi, hRest _ (Finset.notMem_erase i s),
    ofPowerSeries_apply_pow (hq i).one_lt]

theorem eulerProduct_ofPowerSeries_apply_pow
    (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hInjective : Function.Injective q)
    (F : ι → PowerSeries A) (hConst : ∀ i, (F i).constantCoeff = 1)
    (i : ι) (k : ℕ) :
    eulerProduct (fun i ↦ ofPowerSeries (q i) (F i)) (q i ^ k) = (F i).coeff k := by
  classical
  let : Northcott q := ⟨fun b ↦ (Set.finite_Iic b).preimage hInjective.injOn⟩
  have h := tendsTo_eulerProduct_ofPowerSeries q F hConst (q i ^ k)
  have hContains : ∀ᶠ s : Finset ι in atTop, i ∈ s := by
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    exact hs (Finset.mem_singleton_self i)
  obtain ⟨s, hLimit, hi⟩ := (h.and hContains).exists
  exact hLimit.symm.trans (partialEulerProduct_apply_pow q hq hInjective F hConst i k s hi)

end LeftToSolve.BSD

end

section

/-!
# Exact arithmetic for the first 900 Euler coefficients of 234446.a1

The point count at an odd good prime uses the discriminant of the equation
as a quadratic in its second coordinate. A mask records the quadratic
residues, so the character is computed by exact modular arithmetic. The prime-power recurrence and
multiplicativity then evaluate the coefficient table used by the fourth
Mellin moment certificate. The bad local polynomials of this model are
`1 + X` at 2 and `1 - X` at 117223.
-/

open scoped BigOperators

namespace LeftToSolve.BSD.FourierPrefix234446

def fiberDiscriminant (x : ℤ) : ℤ :=
  x * (x * (4 * x - 3) - 316) + 1156

private def squareMask (p : ℕ) : ℕ :=
  (List.range p).foldl (fun acc x ↦ acc ||| (1 <<< (x * x % p))) 0

private theorem testBit_foldl_squareMask (p j a : ℕ) (xs : List ℕ) :
    ((xs.foldl (fun acc x ↦ acc ||| (1 <<< (x * x % p))) a).testBit j = true) ↔
      a.testBit j = true ∨ ∃ x ∈ xs, x * x % p = j := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, List.exists_mem_cons_iff]
    tauto

private theorem testBit_squareMask (p j : ℕ) : (squareMask p).testBit j = true ↔
    ∃ x < p, x * x % p = j := by
  unfold squareMask
  simp [testBit_foldl_squareMask]

private def characterWithMask (p mask : ℕ) (a : ℤ) : ℤ :=
  let r := (a % (p : ℤ)).toNat
  if r = 0 then 0 else if mask.testBit r then 1 else -1

private theorem characterWithMask_eq_legendre (p : ℕ) [Fact p.Prime] (a : ℤ) :
    characterWithMask p (squareMask p) a = legendreSym p a := by
  let : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hV : (a : ZMod p).val = (a % (p : ℤ)).toNat :=
    congrArg Int.toNat (ZMod.val_intCast (n := p) a)
  have hR : (((a % (p : ℤ)).toNat : ℕ) : ZMod p) = (a : ZMod p) := by
    rw [← hV, ZMod.natCast_val, ZMod.cast_id]
  have h0 : (a % (p : ℤ)).toNat = 0 ↔ (a : ZMod p) = 0 := by
    rw [← hV, ZMod.val_eq_zero]
  have hSquare : (squareMask p).testBit (a % (p : ℤ)).toNat = true ↔ IsSquare (a : ZMod p) := by
    rw [testBit_squareMask]
    constructor
    · rintro ⟨x, _, he⟩
      refine ⟨(x : ZMod p), ?_⟩
      rw [← hR, ← he, ZMod.natCast_mod, Nat.cast_mul]
    · rintro ⟨x, hx⟩
      refine ⟨x.val, ZMod.val_lt _, ?_⟩
      have h := congrArg ZMod.val hx
      rwa [hV, ZMod.val_mul, eq_comm] at h
  simp only [characterWithMask, h0]
  split_ifs with ha hs
  · exact ((legendreSym.eq_zero_iff p a).mpr ha).symm
  · exact ((legendreSym.eq_one_iff p ha).mpr (hSquare.mp hs)).symm
  · exact ((legendreSym.eq_neg_one_iff p).mpr (fun h ↦ hs (hSquare.mpr h))).symm

private theorem foldl_add_map (f : ℕ → ℤ) (xs : List ℕ) (a : ℤ) :
    xs.foldl (fun acc x ↦ acc + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

private theorem sum_range_map_eq_sum_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]


def goodPrimeTrace (p : ℕ) : ℤ :=
  let mask := squareMask p
  Neg.neg ((List.range p).foldl (fun (acc : ℤ) (x : ℕ) ↦
    acc + characterWithMask p mask (fiberDiscriminant x)) 0)

theorem goodPrimeTrace_eq_character_sum (p : ℕ) [Fact p.Prime] :
    goodPrimeTrace p = -∑ x : ZMod p, quadraticChar (ZMod p)
      (x * (x * (4 * x - 3) - 316) + 1156) := by
  let : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  simp only [goodPrimeTrace, foldl_add_map, zero_add, sum_range_map_eq_sum_range]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
  intro x
  have hVal : (ZMod.finEquiv p x).val = x.val := by
    cases p with
    | zero => exact (Fin.elim0 x)
    | succ n => rfl
  have hx : (x.val : ZMod p) = ZMod.finEquiv p x := by
    rw [← hVal, ZMod.natCast_val, ZMod.cast_id]
  rw [characterWithMask_eq_legendre p, legendreSym]
  simp only [fiberDiscriminant]
  push_cast
  rw [hx]
  rfl

def primeTrace (p : ℕ) : ℤ :=
  if p = 2 then -1 else if p = 117223 then 1 else goodPrimeTrace p

def primePowerCoefficient (a q : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | n + 2 => a * primePowerCoefficient a q (n + 1) - q * primePowerCoefficient a q n

open PowerSeries in
/-- The recurrence gives the coefficients of the inverse local polynomial. -/
theorem primePowerCoefficient_inv (a q : ℤ) :
    invOfUnit (1 - C a * X + C q * X ^ 2) 1 = mk (primePowerCoefficient a q) := by
  let P : PowerSeries ℤ := 1 - C a * X + C q * X ^ 2
  let S : PowerSeries ℤ := mk (primePowerCoefficient a q)
  have hConst : constantCoeff P = (1 : ℤˣ) := by simp [P]
  have hMul : P * S = 1 := by
    ext n
    have hExpand : P * S = S - C a * (X ^ (1 : ℕ) * S) + C q * (X ^ 2 * S) := by
      simp [P, add_mul, sub_mul, mul_assoc]
    rw [hExpand]
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one, S, coeff_mk]
    cases n with
    | zero => simp [primePowerCoefficient]
    | succ n =>
      cases n with
      | zero => simp [primePowerCoefficient]
      | succ n =>
        rw [if_pos (by omega : 1 ≤ n.succ.succ), if_pos (by omega : 2 ≤ n.succ.succ),
          if_neg (by omega : n.succ.succ ≠ 0), show n.succ.succ - 1 = n + 1 by omega,
          show n.succ.succ - 2 = n by omega]
        change primePowerCoefficient a q (n + 2) - a * primePowerCoefficient a q (n + 1) +
          q * primePowerCoefficient a q n = 0
        rw [primePowerCoefficient]
        ring
  change invOfUnit P 1 = S
  calc
    _ = invOfUnit P 1 * (P * S) := by rw [hMul, mul_one]
    _ = _ := by rw [← mul_assoc, invOfUnit_mul P 1 hConst, one_mul]

def primePowerForCurve (p k : ℕ) : ℤ :=
  primePowerCoefficient (primeTrace p) (if p = 2 ∨ p = 117223 then 0 else (p : ℤ)) k

def coefficient (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, primePowerForCurve p (n.factorization p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The coefficient table of the fourth Mellin moment certificate. -/
def stored : Array ℤ :=
  #[0, 1, -1, -3, 1, -4, 3, -5, -1, 6, 4, -6, -3, -6, 5, 12,
   1, -6, -6, -8, -4, 15, 6, -6, 3, 11, 6, -9, -5, -6, -12, -4,
   -1, 18, 6, 20, 6, -11, 8, 18, 4, -9, -15, -4, -6, -24, 6, -8,
   -3, 18, -11, 18, -6, -10, 9, 24, 5, 24, 6, 0, 12, -7, 4, -30,
   1, 24, -18, -7, -6, 18, -20, -13, -6, -8, 11, -33, -8, 30, -18, 10,
   -4, 9, 9, -3, 15, 24, 4, 18, 6, -6, 24, 30, -6, 12, 8, 32,
   3, 7, -18, -36, 11, 0, -18, -1, 6, -60, 10, 2, -9, -14, -24, 33,
   -5, -6, -24, 24, -6, -36, 0, 30, -12, 25, 7, 27, -4, -24, 30, -15,
   -1, 12, -24, -19, 18, 40, 7, 36, 6, -2, -18, 12, 20, 24, 13, 36,
   6, 24, 8, -54, -11, -2, 33, 16, 8, -36, -30, 16, 18, 9, -10, 30,
   4, 30, -9, -20, -9, -72, 3, 14, -15, 23, -24, -48, -4, 2, -18, -55,
   -6, 0, 6, -20, -24, -26, -30, 21, 6, 44, -12, 36, -8, 45, -32, -12,
   -3, 5, -7, -72, 18, -12, 36, -20, -11, 21, 0, 30, 18, 36, 1, -36,
   -6, 48, 60, -2, -10, 39, -2, 16, 9, 20, 14, 24, 24, 36, -33, 7,
   5, 66, 6, 10, 24, 7, -24, -90, 6, -10, 36, 32, 0, -30, -30, -15,
   12, 11, -25, 0, -7, -72, -27, 48, 4, 9, 24, 6, -30, 36, 15, -72,
   1, 17, -12, 55, 24, -36, 19, -24, -18, 40, -40, 18, -7, -17, -36, -23,
   -6, -90, 2, -66, 18, -15, -12, -24, -20, -16, -24, 9, -13, -96, -36, 45,
   -6, 19, -24, -21, -8, 24, 54, 0, 11, 54, 2, 36, -33, 20, -16, 0,
   -8, 28, 36, -12, 30, 3, -16, -32, -18, 5, -9, 120, 10, 27, -30, 36,
   -4, -6, -30, 48, 9, -66, 20, 42, 9, 40, 72, 1, -3, -66, -14, 28,
   15, 0, -23, 18, 24, 24, 48, -55, 4, -72, -2, -23, 18, -5, 55, 54,
   6, 2, 0, 52, -6, -90, 20, -4, 24, 45, 26, -75, 30, 32, -21, -26,
   -6, -54, -44, 50, 12, -31, -36, 72, 8, 36, -45, -10, 32, 45, 12, -1,
   3, -120, -5, -24, 7, -4, 72, 36, -18, 57, 12, -40, -36, -27, 20, -120,
   11, 10, -21, 24, 0, -36, -30, 66, -18, 25, -36, 6, -1, 0, 36, 12,
   6, -36, -48, 6, -60, -32, 2, -48, 10, -66, -39, 35, 2, -108, -16, 10,
   -9, -10, -20, -72, -14, 48, -24, 23, -24, 108, -36, -11, 33, 24, -7, 6,
   -5, -6, -66, 54, -6, -48, -10, -120, -24, 24, -7, 54, 24, -6, 90, -40,
   -6, -48, 10, -24, -36, 35, -32, -27, 0, 24, 30, -88, 30, -60, 15, -4,
   -12, 66, -11, -90, 25, -28, 0, -4, 7, 60, 72, 40, 27, 36, -48, 144,
   -4, 65, -9, -7, -24, -42, -6, 32, 30, 0, -36, -69, -15, -21, 72, 40,
   -1, 72, -17, 4, 12, 48, -55, -6, -24, 5, 36, -21, -19, 165, 24, 24,
   18, 13, -40, 0, 40, 54, -18, -8, 7, 60, 17, -108, 36, -5, 23, 78,
   6, 56, 90, -20, -2, -42, 66, 48, -18, -50, 15, -132, 12, -30, 24, 24,
   20, -108, 16, -21, 24, 24, -9, -45, 13, 1, 96, 10, 36, 36, -45, -66,
   6, -18, -19, -15, 24, 15, 21, 60, 8, 144, -24, -18, -54, 32, 0, 36,
   -11, -19, -54, -120, -2, 60, -36, -10, 33, 44, -20, -42, 16, -100, 0, 45,
   8, -90, -28, 48, -36, -10, 12, -108, -30, 41, -3, 44, 16, 54, 32, 30,
   18, 41, -5, -144, 9, 66, -120, -14, -10, 6, -27, 60, 30, -108, -36, -78,
   4, 25, 6, -10, 30, -48, -48, 9, -9, 0, 66, -60, -20, 36, -42, 76,
   -9, -48, -40, -2, -72, -15, -1, -108, 3, -160, 66, 36, 14, -21, -28, 42,
   -15, -27, 0, -99, 23, -24, -18, -35, -24, -30, -24, -46, -48, 8, 55, -21,
   -4, 60, 72, -22, 2, 180, 23, -48, -18, 54, 5, 30, -55, 6, -54, 88,
   -6, -96, -2, 0, 0, -14, -52, 60, 6, 24, 90, -144, -20, 45, 4, -21,
   -24, 5, -45, -33, -26, -66, 75, -26, -30, -27, -32, 24, 21, 17, 26, 216,
   6, 42, 54, 34, 44, -144, -50, -26, -12, 8, 31, -18, 36, -10, -72, 32,
   -8, -18, -36, -64, 45, -10, 10, -108, -32, -7, -45, 70, -12, 144, 1, 0,
   -3, -2, 120, -51, 5, -8, 24, -44, -7, -165, 4, 72, -72, 78, -36, 54,
   18, -36, -57, -18, -12, 72, 40, 30, 36, 42, 27, -120, -20, -49, 120, 48,
   -11, -36, -10, 48, 21, -120, -24, 51, 0, -30, 36, -20, 30, 69, -66, 80,
   18, 32, -25, 180, 36, -35, -6, 4, 1, 198, 0, -15, -36, 51, -12, 45,
   -6, -108, 36, -56, 48, 36, -6, -16, 60, 7, 32, 48, -2, -92, 48, -125,
   -10, -27, 66, 66, 39, -28, -35, 192, -2, -42, 108, 41, 16, -135, -10, 25,
   9, -8, 10, -57, 20, -60, 72, 42, 14, 42, -48, 120, 24, 12, -23, -72,
   24, 19, -108, -4, 36, 0, 11, -1, -33, 75, -24, -54, 7, 64, -6, 80,
   5, -108, 6, 24, 66
  ]

private def tracePasses (p : ℕ) : Bool :=
  if p.Prime then decide (primeTrace p = stored[p]?.getD 0) else true

private def traceChunk (i : ℕ) : Bool :=
  (List.range' (25 * i) (min 25 (901 - 25 * i))).all tracePasses

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk00 : traceChunk 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk01 : traceChunk 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk02 : traceChunk 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk03 : traceChunk 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk04 : traceChunk 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk05 : traceChunk 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk06 : traceChunk 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk07 : traceChunk 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk08 : traceChunk 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk09 : traceChunk 9 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk10 : traceChunk 10 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk11 : traceChunk 11 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk12 : traceChunk 12 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk13 : traceChunk 13 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk14 : traceChunk 14 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk15 : traceChunk 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk16 : traceChunk 16 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk17 : traceChunk 17 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk18 : traceChunk 18 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk19 : traceChunk 19 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk20 : traceChunk 20 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk21 : traceChunk 21 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk22 : traceChunk 22 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk23 : traceChunk 23 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk24 : traceChunk 24 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk25 : traceChunk 25 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk26 : traceChunk 26 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk27 : traceChunk 27 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk28 : traceChunk 28 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk29 : traceChunk 29 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk30 : traceChunk 30 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk31 : traceChunk 31 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk32 : traceChunk 32 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk33 : traceChunk 33 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk34 : traceChunk 34 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk35 : traceChunk 35 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk36 : traceChunk 36 = true := by decide +kernel

private theorem traceChunk_passes (i : ℕ) (hi : i < 37) : traceChunk i = true := by
  interval_cases i
  · exact traceChunk00
  · exact traceChunk01
  · exact traceChunk02
  · exact traceChunk03
  · exact traceChunk04
  · exact traceChunk05
  · exact traceChunk06
  · exact traceChunk07
  · exact traceChunk08
  · exact traceChunk09
  · exact traceChunk10
  · exact traceChunk11
  · exact traceChunk12
  · exact traceChunk13
  · exact traceChunk14
  · exact traceChunk15
  · exact traceChunk16
  · exact traceChunk17
  · exact traceChunk18
  · exact traceChunk19
  · exact traceChunk20
  · exact traceChunk21
  · exact traceChunk22
  · exact traceChunk23
  · exact traceChunk24
  · exact traceChunk25
  · exact traceChunk26
  · exact traceChunk27
  · exact traceChunk28
  · exact traceChunk29
  · exact traceChunk30
  · exact traceChunk31
  · exact traceChunk32
  · exact traceChunk33
  · exact traceChunk34
  · exact traceChunk35
  · exact traceChunk36

/-- Recompute the recorded prime traces by exact finite field arithmetic. -/
theorem primeTrace_eq_stored (p : ℕ) (hp : p.Prime) (hBound : p < 901) :
    primeTrace p = stored[p]?.getD 0 := by
  let i := p / 25
  have hi : i < 37 := by dsimp [i]; omega
  have hMem : p ∈ List.range' (25 * i) (min 25 (901 - 25 * i)) := by
    refine List.mem_range'.2 ⟨p % 25, ?_, ?_⟩ <;> dsimp [i] <;> omega
  have h := List.all_eq_true.mp (traceChunk_passes i hi) p hMem
  simpa [tracePasses, hp] using h

private def coefficientUsingTable (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    primePowerCoefficient (stored[p]?.getD 0) (if p = 2 ∨ p = 117223 then 0 else (p : ℤ))
      (n.factorization p)

private def coefficientChunk (i : ℕ) : Bool :=
  (List.range' (25 * i) (min 25 (901 - 25 * i))).all
    (fun n ↦ decide (coefficientUsingTable n = stored[n]?.getD 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk00 : coefficientChunk 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk01 : coefficientChunk 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk02 : coefficientChunk 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk03 : coefficientChunk 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk04 : coefficientChunk 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk05 : coefficientChunk 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk06 : coefficientChunk 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk07 : coefficientChunk 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk08 : coefficientChunk 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk09 : coefficientChunk 9 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk10 : coefficientChunk 10 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk11 : coefficientChunk 11 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk12 : coefficientChunk 12 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk13 : coefficientChunk 13 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk14 : coefficientChunk 14 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk15 : coefficientChunk 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk16 : coefficientChunk 16 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk17 : coefficientChunk 17 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk18 : coefficientChunk 18 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk19 : coefficientChunk 19 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk20 : coefficientChunk 20 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk21 : coefficientChunk 21 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk22 : coefficientChunk 22 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk23 : coefficientChunk 23 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk24 : coefficientChunk 24 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk25 : coefficientChunk 25 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk26 : coefficientChunk 26 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk27 : coefficientChunk 27 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk28 : coefficientChunk 28 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk29 : coefficientChunk 29 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk30 : coefficientChunk 30 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk31 : coefficientChunk 31 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk32 : coefficientChunk 32 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk33 : coefficientChunk 33 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk34 : coefficientChunk 34 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk35 : coefficientChunk 35 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem coefficientChunk36 : coefficientChunk 36 = true := by decide +kernel

private theorem coefficientChunk_passes (i : ℕ) (hi : i < 37) :
    coefficientChunk i = true := by
  interval_cases i
  · exact coefficientChunk00
  · exact coefficientChunk01
  · exact coefficientChunk02
  · exact coefficientChunk03
  · exact coefficientChunk04
  · exact coefficientChunk05
  · exact coefficientChunk06
  · exact coefficientChunk07
  · exact coefficientChunk08
  · exact coefficientChunk09
  · exact coefficientChunk10
  · exact coefficientChunk11
  · exact coefficientChunk12
  · exact coefficientChunk13
  · exact coefficientChunk14
  · exact coefficientChunk15
  · exact coefficientChunk16
  · exact coefficientChunk17
  · exact coefficientChunk18
  · exact coefficientChunk19
  · exact coefficientChunk20
  · exact coefficientChunk21
  · exact coefficientChunk22
  · exact coefficientChunk23
  · exact coefficientChunk24
  · exact coefficientChunk25
  · exact coefficientChunk26
  · exact coefficientChunk27
  · exact coefficientChunk28
  · exact coefficientChunk29
  · exact coefficientChunk30
  · exact coefficientChunk31
  · exact coefficientChunk32
  · exact coefficientChunk33
  · exact coefficientChunk34
  · exact coefficientChunk35
  · exact coefficientChunk36

private theorem coefficientUsingTable_eq_stored (n : ℕ) (hn : n < 901) :
    coefficientUsingTable n = stored[n]?.getD 0 := by
  let i := n / 25
  have hi : i < 37 := by dsimp [i]; omega
  have hMem : n ∈ List.range' (25 * i) (min 25 (901 - 25 * i)) := by
    refine List.mem_range'.2 ⟨n % 25, ?_, ?_⟩ <;> dsimp [i] <;> omega
  exact of_decide_eq_true (List.all_eq_true.mp (coefficientChunk_passes i hi) n hMem)

/-- Exact agreement of the geometric trace model and the recorded coefficients. -/
theorem coefficient_eq_stored (n : ℕ) (hn : n < 901) : coefficient n = stored[n]?.getD 0 := by
  rw [← coefficientUsingTable_eq_stored n hn]
  unfold coefficient coefficientUsingTable
  by_cases h0 : n = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpBound := (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mem_primeFactors hp)).trans_lt hn
    rw [primePowerForCurve, primeTrace_eq_stored p hp' hpBound]

/-- The finite local-factor calculation transfers to any multiplicative
Dirichlet series with the stated prime-power coefficients. -/
theorem multiplicative_eq_stored (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hEuler : ∀ p : ℕ, p.Prime → p < 901 → ∀ k : ℕ, f (p ^ k) = primePowerForCurve p k)
    (n : ℕ) (hn : n < 901) : f n = stored[n]?.getD 0 := by
  rw [← coefficient_eq_stored n hn, coefficient]
  by_cases h0 : n = 0
  · simp [h0]
  · rw [if_neg h0, ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf h0]
    change (∏ p ∈ n.primeFactors, f (p ^ n.factorization p)) = _
    apply Finset.prod_congr rfl
    intro p hp
    exact hEuler p (Nat.prime_of_mem_primeFactors hp)
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mem_primeFactors hp)).trans_lt hn) _

end LeftToSolve.BSD.FourierPrefix234446

end

section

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

end

section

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

end

#print axioms LeftToSolve.BSD.model234446_LFunction_apply_pow
#print axioms LeftToSolve.BSD.model234446_LFunction_prefix
