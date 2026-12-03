-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-!
# Two-descent in a cubic algebra

If `z² = x - θ` in the cubic algebra with `θ³ + Aθ + B = 0`, the
coordinates of this identity give the rational trace and pairwise products
needed to construct a half of `(x,y)`. The proof checks the tangent and
doubling formulas in the affine point group.
Over an irreducible cubic this gives an injection from the point group
modulo doubles into squareclasses with trivial norm.

See Bekker and Zarhin, Division by 2 of rational points on elliptic curves,
https://arxiv.org/abs/1702.02255.
-/

namespace LeftToSolve.BSD

open Polynomial WeierstrassCurve

def shortCurve {F : Type*} [Field F] (A B : F) : WeierstrassCurve.Affine F :=
  ⟨0, 0, 0, A, B⟩

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

omit [CharZero F] [DecidableEq F] in
private theorem short_nonsingular_equation {A B x y : F}
    (h : (shortCurve A B).Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have hEq := ((Affine.nonsingular_iff' x y).mp h).1
  simpa [Affine.equation_iff, shortCurve] using hEq

omit [CharZero F] [DecidableEq F] in
private def cubicTrace (A u w : F) : F := 3 * u - 2 * A * w

omit [CharZero F] [DecidableEq F] in
private def cubicPairSum (A B u v w : F) : F :=
  3 * u ^ 2 - 4 * A * u * w + A * v ^ 2 + 3 * B * v * w + A ^ 2 * w ^ 2

omit [CharZero F] [DecidableEq F] in
private def cubicNorm (A B u v w : F) : F :=
  u * ((u - A * w) ^ 2 + v * (A * v + B * w)) +
    B * w * (v * (u - A * w) + w * (A * v + B * w)) -
    B * v * (v ^ 2 - w * (u - A * w))

omit [CharZero F] [DecidableEq F] in
private theorem cubic_invariants_square (A B u v w : F) :
    let u₀ := u ^ 2 - 2 * B * v * w
    let u₁ := 2 * u * v - 2 * A * v * w - B * w ^ 2
    let u₂ := v ^ 2 + 2 * u * w - A * w ^ 2
    let s := cubicTrace A u w
    let t := cubicPairSum A B u v w
    let n := cubicNorm A B u v w
    s ^ 2 - 2 * t = cubicTrace A u₀ u₂ ∧
      t ^ 2 - 2 * s * n = cubicPairSum A B u₀ u₁ u₂ ∧
      n ^ 2 = cubicNorm A B u₀ u₁ u₂ := by
  dsimp only [cubicTrace, cubicPairSum, cubicNorm]
  exact ⟨by ring, by ring, by ring⟩

private theorem shortPoint_divisible_of_trace_data {A B x y : F}
    [(shortCurve A B).IsElliptic] (hP : (shortCurve A B).Nonsingular x y)
    {s t : F} (hS : s ^ 2 - 2 * t = 3 * x)
    (hU : t ^ 2 + 2 * s * y = 3 * x ^ 2 + A) :
    ∃ Q : (shortCurve A B).Point, 2 • Q = WeierstrassCurve.Affine.Point.some x y hP := by
  let W := shortCurve A B
  let xQ := x + t
  let yQ := -s * t - y
  have hEq := short_nonsingular_equation hP
  have hLine (z : F) : (x + z) ^ 3 + A * (x + z) + B - (-s * z - y) ^ 2 =
      z * (z - t) ^ 2 := by
    linear_combination -hEq - z * hU - z ^ 2 * hS
  have hTangency : 3 * xQ ^ 2 + A = (-s) * (2 * yQ) := by
    dsimp only [xQ, yQ]
    linear_combination -hU - (2 * t) * hS
  have hQ : W.Nonsingular xQ yQ := by
    apply (Affine.equation_iff_nonsingular (W := W)).mp
    have h := hLine t
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_eq_zero] at h
    simpa [Affine.equation_iff, W, shortCurve, xQ, yQ] using h.symm
  have hy : yQ ≠ 0 := by
    intro hy
    have hTan : 3 * xQ ^ 2 + A = 0 := hTangency.trans (by rw [hy, mul_zero, mul_zero])
    have hs := ((Affine.nonsingular_iff' xQ yQ).mp hQ).2
    simp [W, shortCurve, hy, hTan] at hs
  have hyNeg : yQ ≠ W.negY xQ yQ := by
    intro h
    have hEq : yQ = -yQ := by simpa [W, shortCurve, Affine.negY] using h
    apply hy
    linear_combination (1 / 2 : F) * hEq
  have hSlope : W.slope xQ xQ yQ yQ = -s := by
    rw [Affine.slope_of_Y_ne rfl hyNeg]
    have hNegY : W.negY xQ yQ = -yQ := by simp [W, shortCurve, Affine.negY]
    rw [hNegY]
    change (3 * xQ ^ 2 + 2 * 0 * xQ + A - 0 * yQ) / (yQ - -yQ) = -s
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    apply (div_eq_iff (sub_ne_zero.mpr (hNegY ▸ hyNeg))).mpr
    rw [hTangency]
    ring
  have hAddX : W.addX xQ xQ (-s) = x := by
    change (-s) ^ 2 + 0 * (-s) - 0 - xQ - xQ = x
    dsimp only [xQ]
    linear_combination hS
  have hAddY : W.addY xQ xQ yQ (-s) = y := by
    rw [Affine.addY, Affine.negAddY, hAddX]
    change -((-s) * (x - xQ) + yQ) - 0 * x - 0 = y
    dsimp only [xQ, yQ]
    ring
  refine ⟨Affine.Point.some xQ yQ hQ, ?_⟩
  rw [two_nsmul, Affine.Point.add_of_Y_ne hyNeg]
  simp only [Affine.Point.some.injEq]
  exact ⟨by rw [hSlope, hAddX], by rw [hSlope, hAddY]⟩

/-- The three coordinates of `(u + vθ + wθ²)² = x - θ` certify
that the indicated affine point is twice a point over the base field. -/
theorem shortPoint_divisible_by_two_of_cubic_square_coordinates {A B x y : F}
    [(shortCurve A B).IsElliptic] (hP : (shortCurve A B).Nonsingular x y)
    {u v w : F} (h₀ : u ^ 2 - 2 * B * v * w = x)
    (h₁ : 2 * u * v - 2 * A * v * w - B * w ^ 2 = -1)
    (h₂ : v ^ 2 + 2 * u * w - A * w ^ 2 = 0) :
    ∃ Q : (shortCurve A B).Point, 2 • Q = WeierstrassCurve.Affine.Point.some x y hP := by
  let s := cubicTrace A u w
  let t := cubicPairSum A B u v w
  let n := cubicNorm A B u v w
  have h := cubic_invariants_square A B u v w
  dsimp only at h
  rw [h₀, h₁, h₂] at h
  have hS : s ^ 2 - 2 * t = 3 * x := by simpa [s, t, cubicTrace] using h.1
  have hT : t ^ 2 - 2 * s * n = 3 * x ^ 2 + A := by
    simpa [s, t, n, cubicPairSum] using h.2.1
  have hN : n ^ 2 = y ^ 2 := by
    rw [short_nonsingular_equation hP]
    calc
      n ^ 2 = cubicNorm A B x (-1) 0 := h.2.2
      _ = x ^ 3 + A * x + B := by unfold cubicNorm; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hN with hNy | hNy
  · apply shortPoint_divisible_of_trace_data hP (s := -s) (t := t)
    · simpa only [neg_sq] using hS
    · rw [hNy] at hT
      linear_combination hT
  · apply shortPoint_divisible_of_trace_data hP hS
    rw [hNy] at hT
    linear_combination hT

/-- The polynomial defining the cubic algebra of the short Weierstrass model. -/
noncomputable def shortCubic {F : Type*} [Field F] (A B : F) : F[X] :=
  X ^ 3 + (C A * X + C B)

omit [CharZero F] [DecidableEq F] in
private theorem shortCubic_degree (A B : F) : (shortCubic A B).degree = 3 := by
  have h : (C A * X + C B).degree < (X ^ 3 : F[X]).degree := by
    rw [degree_X_pow]
    exact degree_linear_lt.trans (by norm_num)
  rw [shortCubic, degree_add_eq_left_of_degree_lt h, degree_X_pow]
  rfl

omit [CharZero F] [DecidableEq F] in
private theorem shortCubic_monic (A B : F) : (shortCubic A B).Monic :=
  monic_X_pow_add (degree_linear_lt.trans (by norm_num))

omit [CharZero F] [DecidableEq F] in
private noncomputable def cubicCoordinates (u v w : F) : F[X] :=
  C u + C v * X + C w * X ^ 2

omit [CharZero F] [DecidableEq F] in
private theorem cubicCoordinates_degree (u v w : F) : (cubicCoordinates u v w).degree < 3 := by
  simpa only [cubicCoordinates, add_assoc, add_comm, add_left_comm] using
    (degree_quadratic_lt (a := w) (b := v) (c := u))

omit [CharZero F] [DecidableEq F] in
private theorem cubicCoordinates_square_mod (A B u v w : F) :
    cubicCoordinates u v w ^ 2 -
      cubicCoordinates (u ^ 2 - 2 * B * v * w)
        (2 * u * v - 2 * A * v * w - B * w ^ 2) (v ^ 2 + 2 * u * w - A * w ^ 2) =
      shortCubic A B * (C (2 * v * w) + C (w ^ 2) * X) := by
  simp only [cubicCoordinates, shortCubic, map_mul, map_pow, map_add, map_sub, map_ofNat]
  ring

omit [CharZero F] [DecidableEq F] in
private theorem cubicCoordinates_of_square {A B x : F}
    (hs : IsSquare (algebraMap F (AdjoinRoot (shortCubic A B)) x -
      AdjoinRoot.root (shortCubic A B))) :
    ∃ u v w : F, u ^ 2 - 2 * B * v * w = x ∧
      2 * u * v - 2 * A * v * w - B * w ^ 2 = -1 ∧
      v ^ 2 + 2 * u * w - A * w ^ 2 = 0 := by
  let g := shortCubic A B
  have hMonic : g.Monic := shortCubic_monic A B
  have hDegree : g.degree = 3 := shortCubic_degree A B
  have hNatDegree : g.natDegree = 3 := natDegree_eq_of_degree_eq_some hDegree
  have hg : g ≠ 1 := fun h => by simp [h] at hNatDegree
  obtain ⟨z, hz⟩ := hs
  have hzSq : z ^ 2 = algebraMap F (AdjoinRoot g) x - AdjoinRoot.root g := by
    rw [pow_two]
    exact hz.symm
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (g := g) z
  let r := p %ₘ g
  have hr : r.natDegree < 3 := hNatDegree ▸ natDegree_modByMonic_lt p hMonic hg
  have hPoly : r = cubicCoordinates (r.coeff 0) (r.coeff 1) (r.coeff 2) := by
    simpa only [cubicCoordinates, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, mul_one] using r.as_sum_range_C_mul_X_pow' hr
  obtain ⟨u, v, w, hzCoord⟩ : ∃ u v w, AdjoinRoot.mk g (cubicCoordinates u v w) = z := by
    refine ⟨r.coeff 0, r.coeff 1, r.coeff 2, ?_⟩
    rw [← hPoly]
    exact (AdjoinRoot.mk_leftInverse hMonic (AdjoinRoot.mk g p)).trans hp
  let a := u ^ 2 - 2 * B * v * w
  let b := 2 * u * v - 2 * A * v * w - B * w ^ 2
  let c := v ^ 2 + 2 * u * w - A * w ^ 2
  have hRes : AdjoinRoot.mk g (cubicCoordinates a b c) =
      AdjoinRoot.mk g (cubicCoordinates x (-1) 0) := by
    calc
      _ = AdjoinRoot.mk g (cubicCoordinates u v w ^ 2) :=
        (AdjoinRoot.mk_eq_mk.mpr ⟨_, cubicCoordinates_square_mod A B u v w⟩).symm
      _ = _ := by
        rw [map_pow, hzCoord, hzSq]
        simp [cubicCoordinates, AdjoinRoot.algebraMap_eq, sub_eq_add_neg]
  have hResidue := congrArg (AdjoinRoot.modByMonicHom hMonic) hRes
  change cubicCoordinates a b c %ₘ g = cubicCoordinates x (-1) 0 %ₘ g at hResidue
  have hRemainder (u v w : F) : cubicCoordinates u v w %ₘ g = cubicCoordinates u v w :=
    (modByMonic_eq_self_iff hMonic).mpr (hDegree ▸ cubicCoordinates_degree u v w)
  rw [hRemainder, hRemainder] at hResidue
  refine ⟨u, v, w, ?_, ?_, ?_⟩
  · simpa [cubicCoordinates, coeff_C_mul_X, coeff_C_mul_X_pow] using
      congrArg (fun p : F[X] => p.coeff 0) hResidue
  · simpa [cubicCoordinates, coeff_C_mul_X, coeff_C_mul_X_pow] using
      congrArg (fun p : F[X] => p.coeff 1) hResidue
  · simpa [cubicCoordinates, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X] using
      congrArg (fun p : F[X] => p.coeff 2) hResidue

/-- If `x - θ` is a square in the cubic algebra, then `(x,y)` is twice a rational point
over the base field. This implication holds even if the cubic is reducible. -/
theorem shortPoint_divisible_by_two_of_cubic_square {A B x y : F}
    [(shortCurve A B).IsElliptic] (hP : (shortCurve A B).Nonsingular x y)
    (hs : IsSquare (algebraMap F (AdjoinRoot (shortCubic A B)) x -
      AdjoinRoot.root (shortCubic A B))) :
    ∃ Q : (shortCurve A B).Point, 2 • Q = Affine.Point.some x y hP := by
  obtain ⟨u, v, w, h₀, h₁, h₂⟩ := cubicCoordinates_of_square hs
  exact shortPoint_divisible_by_two_of_cubic_square_coordinates hP h₀ h₁ h₂

/-- The usual descent value `x - θ` of a finite point. -/
noncomputable def shortDescentValue {F : Type*} [Field F] (A B x : F) :
    AdjoinRoot (shortCubic A B) :=
  algebraMap F (AdjoinRoot (shortCubic A B)) x - AdjoinRoot.root (shortCubic A B)

omit [CharZero F] [DecidableEq F] in
/-- The norm of the descent value is the cubic evaluated at the point's x-coordinate. -/
theorem shortDescentValue_norm (A B x : F) :
    Algebra.norm F (shortDescentValue A B x) = x ^ 3 + A * x + B := by
  let g := shortCubic A B
  have hMonic : g.Monic := shortCubic_monic A B
  let pb := AdjoinRoot.powerBasis' hMonic
  have hMin : minpoly F pb.gen = g := by
    change minpoly F (AdjoinRoot.root g) = g
    rw [AdjoinRoot.minpoly_root hMonic.ne_zero, hMonic, inv_one, C_1, mul_one]
  rw [Algebra.norm_eq_matrix_det pb.basis]
  change (Algebra.leftMulMatrix pb.basis (algebraMap F (AdjoinRoot g) x - pb.gen)).det = _
  rw [map_sub, AlgHom.commutes, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def,
    ← Matrix.scalar_apply,
    ← Matrix.eval_charpoly, charpoly_leftMulMatrix, hMin]
  simp [g, shortCubic, add_assoc]

omit [CharZero F] [DecidableEq F] in
private theorem short_addPolynomial (A B x y slope : F) :
    (shortCurve A B).addPolynomial x y slope =
      (C slope * (X - C x) + C y) ^ 2 - shortCubic A B := by
  simp [Affine.addPolynomial, Affine.polynomial, Affine.linePolynomial, shortCurve, shortCubic,
    eval_add, eval_sub, eval_mul, eval_pow, add_assoc]

omit [CharZero F] in
/-- The descent values at two points and their sum have square product whenever the
secant or tangent is finite. -/
theorem shortDescentValue_secant_square {A B x₁ y₁ x₂ y₂ : F}
    (P : (shortCurve A B).Equation x₁ y₁) (Q : (shortCurve A B).Equation x₂ y₂)
    (h : ¬(x₁ = x₂ ∧ y₁ = (shortCurve A B).negY x₂ y₂)) :
    let W := shortCurve A B
    let x₃ := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)
    IsSquare (shortDescentValue A B x₁ * shortDescentValue A B x₂ *
      shortDescentValue A B x₃) := by
  let g := shortCubic A B
  let W := shortCurve A B
  let slope := W.slope x₁ x₂ y₁ y₂
  let x₃ := W.addX x₁ x₂ slope
  let m := AdjoinRoot.mk g
  have hPoly : (C slope * (X - C x₁) + C y₁) ^ 2 - g =
      -((X - C x₁) * (X - C x₂) * (X - C x₃)) :=
    (short_addPolynomial A B x₁ y₁ slope).symm.trans (Affine.addPolynomial_slope P Q h)
  have hEval := congrArg m hPoly
  change m ((C slope * (X - C x₁) + C y₁) ^ 2 - g) =
    m (-((X - C x₁) * (X - C x₂) * (X - C x₃))) at hEval
  simp only [map_sub, map_add, map_neg, map_mul, m, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X, AdjoinRoot.mk_self, sub_zero, pow_two] at hEval
  refine ⟨(AdjoinRoot.of g slope) * (AdjoinRoot.root g - AdjoinRoot.of g x₁) +
    AdjoinRoot.of g y₁, ?_⟩
  simp only [shortDescentValue, AdjoinRoot.algebraMap_eq]
  linear_combination -hEval

omit [CharZero F] [DecidableEq F] in
private theorem shortDescentValue_mul_inverse {A B x y : F}
    (hP : (shortCurve A B).Nonsingular x y) (hy : y ≠ 0) :
    ∃ r, shortDescentValue A B x * r = 1 := by
  let g := shortCubic A B
  let f := AdjoinRoot.of g
  let θ := AdjoinRoot.root g
  have hθ : θ ^ 3 + f A * θ + f B = 0 := by
    have h := AdjoinRoot.mk_self (f := g)
    change AdjoinRoot.mk g (X ^ 3 + (C A * X + C B)) = 0 at h
    simpa only [f, θ, map_pow, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, add_assoc]
      using h
  let v := f x ^ 2 + f x * θ + θ ^ 2 + f A
  have hProd : (f x - θ) * v = f (y ^ 2) := by
    rw [short_nonsingular_equation hP, map_add, map_add, map_pow, map_mul]
    dsimp only [v]
    linear_combination -hθ
  refine ⟨f ((y ^ 2)⁻¹) * v, ?_⟩
  change (f x - θ) * (f ((y ^ 2)⁻¹) * v) = 1
  calc
    _ = f ((y ^ 2)⁻¹) * ((f x - θ) * v) := by ring
    _ = 1 := by rw [hProd, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hy), map_one]

/-- A finite point is divisible by two over the base field exactly when its descent
value is a square in the cubic algebra. -/
theorem shortPoint_divisible_by_two_iff_cubic_square {A B x y : F}
    [(shortCurve A B).IsElliptic] (hP : (shortCurve A B).Nonsingular x y) :
    (∃ Q : (shortCurve A B).Point, 2 • Q = Affine.Point.some x y hP) ↔
      IsSquare (shortDescentValue A B x) := by
  refine ⟨?_, shortPoint_divisible_by_two_of_cubic_square hP⟩
  rintro ⟨(_ | ⟨u, v, hQ⟩), h⟩
  · change 2 • (0 : (shortCurve A B).Point) = _ at h
    rw [nsmul_zero] at h
    cases h
  rw [two_nsmul] at h
  let W := shortCurve A B
  have hy : v ≠ W.negY u v := by
    intro hv
    rw [Affine.Point.add_self_of_Y_eq hv] at h
    cases h
  have hv : v ≠ 0 := by
    intro hv
    apply hy
    simp [W, shortCurve, hv]
  rw [Affine.Point.add_of_Y_ne hy] at h
  simp only [Affine.Point.some.injEq] at h
  have hs := shortDescentValue_secant_square hQ.left hQ.left (fun h => hy h.2)
  change IsSquare (shortDescentValue A B u * shortDescentValue A B u *
    shortDescentValue A B (W.addX u u (W.slope u u v v))) at hs
  rw [h.1] at hs
  obtain ⟨r, hr⟩ := shortDescentValue_mul_inverse hQ hv
  obtain ⟨z, hz⟩ := hs
  let d := shortDescentValue A B u
  change d * r = 1 at hr
  refine ⟨r * z, ?_⟩
  calc
    shortDescentValue A B x = (d * r) * (d * r) * shortDescentValue A B x := by rw [hr]; ring
    _ = r * r * (d * d * shortDescentValue A B x) := by ring
    _ = _ := by rw [hz]; ring

/-- The multiplicative group of a field modulo the squares of units. -/
abbrev UnitSquareClasses (K : Type*) [Field K] :=
  Kˣ ⧸ (powMonoidHom (α := Kˣ) 2).range

private def unitSquareClass {K : Type*} [Field K] : Kˣ →* UnitSquareClasses K :=
  QuotientGroup.mk' (powMonoidHom (α := Kˣ) 2).range

private theorem unitSquareClass_eq_one_iff {K : Type*} [Field K] (u : Kˣ) :
    unitSquareClass u = 1 ↔ IsSquare (u : K) := by
  rw [unitSquareClass, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(v : K), ?_⟩
    have h := congrArg (fun w : Kˣ => (w : K)) hv
    simpa [pow_two, Units.val_mul] using h.symm
  · rintro ⟨v, hv⟩
    have hv₀ : v ≠ 0 := by
      intro h
      simp [h] at hv
    refine ⟨Units.mk0 v hv₀, Units.ext ?_⟩
    simpa [pow_two, Units.val_mul] using hv.symm

private theorem unitSquareClass_mul_self {K : Type*} [Field K] (u : Kˣ) :
    unitSquareClass u * unitSquareClass u = 1 := by
  rw [← map_mul]
  exact (unitSquareClass_eq_one_iff (u * u)).mpr ⟨(u : K), rfl⟩

/-- A field norm sends squares to squares and therefore induces a map on squareclasses. -/
noncomputable def squareClassNorm (K L : Type*) [Field K] [Field L] [Algebra K L] :
    UnitSquareClasses L →* UnitSquareClasses K :=
  QuotientGroup.map (powMonoidHom (α := Lˣ) 2).range (powMonoidHom (α := Kˣ) 2).range
    (Units.map (Algebra.norm K : L →* K)) (by
      rintro u ⟨v, rfl⟩
      exact ⟨Units.map (Algebra.norm K : L →* K) v, (map_pow _ v 2).symm⟩)

private theorem squareClassNorm_of_unit {K L : Type*} [Field K] [Field L] [Algebra K L]
    (u : Lˣ) : squareClassNorm K L (unitSquareClass u) =
      unitSquareClass (Units.map (Algebra.norm K : L →* K) u) :=
  rfl

omit [CharZero F] [DecidableEq F] in
theorem shortDescentValue_ne_zero (A B x : F) :
    shortDescentValue A B x ≠ 0 := by
  let g := shortCubic A B
  have h₁ : (C x - X : F[X]).degree = 1 := by
    rw [← neg_sub, degree_neg, degree_X_sub_C]
  have h₂ : (C x - X : F[X]) ≠ 0 := by
    intro h
    simp [h] at h₁
  have h₃ : (C x - X : F[X]).degree < g.degree := by
    rw [h₁, shortCubic_degree A B]
    norm_num
  have h := AdjoinRoot.mk_ne_zero_of_degree_lt (shortCubic_monic A B) h₂ h₃
  simpa [shortDescentValue, AdjoinRoot.algebraMap_eq] using h

omit [CharZero F] [DecidableEq F] in
private noncomputable def shortDescentUnit (A B x : F)
    [Fact (Irreducible (shortCubic A B))] : (AdjoinRoot (shortCubic A B))ˣ :=
  Units.mk0 (shortDescentValue A B x) (shortDescentValue_ne_zero A B x)

section TwoDescent

variable (A B : F) [(shortCurve A B).IsElliptic] [Fact (Irreducible (shortCubic A B))]

-- Use the group structures selected by the quotient construction.
local instance (priority := 2000) : AddZeroClass (shortCurve A B).Point :=
  (inferInstance : AddCommGroup (shortCurve A B).Point).toAddZeroClass

local instance (priority := 2000) (K : Type*) [Field K] :
    AddZeroClass (Additive (UnitSquareClasses K)) :=
  (inferInstance : AddMonoid (Additive (UnitSquareClasses K))).toAddZeroClass

private noncomputable def shortDescentClass :
    (shortCurve A B).Point → Additive (UnitSquareClasses (AdjoinRoot (shortCubic A B)))
  | .zero => 0
  | .some x _ _ => Additive.ofMul (unitSquareClass (shortDescentUnit A B x))

set_option backward.isDefEq.respectTransparency.types false in
/-- The usual two-descent map to squareclasses when the cubic has no base-field root. -/
noncomputable def shortTwoDescent :
    (shortCurve A B).Point →+ Additive (UnitSquareClasses (AdjoinRoot (shortCubic A B))) where
  toFun := shortDescentClass A B
  map_zero' := rfl
  map_add' := by
    intro P Q
    cases P with
    | zero =>
      change shortDescentClass A B (0 + Q) = 0 + shortDescentClass A B Q
      rw [zero_add]
      exact (zero_add (shortDescentClass A B Q)).symm
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        let P := Affine.Point.some x₁ y₁ h₁
        change shortDescentClass A B (P + 0) = shortDescentClass A B P + 0
        rw [add_zero]
        exact (add_zero (shortDescentClass A B P)).symm
      | some x₂ y₂ h₂ =>
        let W := shortCurve A B
        by_cases h : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
        · rw [Affine.Point.add_of_Y_eq h.1 h.2]
          change 1 = unitSquareClass (shortDescentUnit A B x₁) *
            unitSquareClass (shortDescentUnit A B x₂)
          rw [← h.1]
          exact (unitSquareClass_mul_self (shortDescentUnit A B x₁)).symm
        · rw [Affine.Point.add_some h]
          let x₃ := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)
          let u₁ := shortDescentUnit A B x₁
          let u₂ := shortDescentUnit A B x₂
          let u₃ := shortDescentUnit A B x₃
          change unitSquareClass u₃ = unitSquareClass u₁ * unitSquareClass u₂
          have hMul : unitSquareClass u₁ * unitSquareClass u₂ * unitSquareClass u₃ = 1 := by
            rw [← map_mul, ← map_mul]
            apply (unitSquareClass_eq_one_iff _).mpr
            exact shortDescentValue_secant_square h₁.left h₂.left h
          exact calc
            unitSquareClass u₃ =
                (unitSquareClass u₁ * unitSquareClass u₂ * unitSquareClass u₃) *
                  unitSquareClass u₃ := by
              rw [hMul]
              exact (one_mul (unitSquareClass u₃)).symm
            _ = unitSquareClass u₁ * unitSquareClass u₂ := by
              rw [mul_assoc, unitSquareClass_mul_self]
              exact mul_one (unitSquareClass u₁ * unitSquareClass u₂)

/-- The kernel of two-descent consists exactly of doubles. -/
theorem shortTwoDescent_ker : (shortTwoDescent A B).ker =
    (nsmulAddMonoidHom (α := (shortCurve A B).Point) 2).range := by
  ext P
  change shortTwoDescent A B P = 0 ↔ ∃ Q : (shortCurve A B).Point, 2 • Q = P
  cases P with
  | zero => exact ⟨fun _ => ⟨0, nsmul_zero 2⟩, fun _ => rfl⟩
  | some x y h =>
    change unitSquareClass (shortDescentUnit A B x) = 1 ↔
      ∃ Q : (shortCurve A B).Point, 2 • Q = Affine.Point.some x y h
    rw [unitSquareClass_eq_one_iff]
    exact (shortPoint_divisible_by_two_iff_cubic_square h).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Two-descent induces an injective map out of the point group modulo doubles. -/
noncomputable def shortTwoDescentQuotient :
    ((shortCurve A B).Point ⧸ (nsmulAddMonoidHom (α := (shortCurve A B).Point) 2).range) →+
      Additive (UnitSquareClasses (AdjoinRoot (shortCubic A B))) := by
  refine QuotientAddGroup.lift
    (nsmulAddMonoidHom (α := (shortCurve A B).Point) 2).range (shortTwoDescent A B) ?_
  rw [shortTwoDescent_ker]

set_option backward.isDefEq.respectTransparency.types false in
theorem shortTwoDescentQuotient_injective :
    Function.Injective (shortTwoDescentQuotient A B) := by
  unfold shortTwoDescentQuotient
  apply (QuotientAddGroup.injective_lift_iff _ _ _).mpr
  exact (shortTwoDescent_ker A B).symm

omit [CharZero F] [(shortCurve A B).IsElliptic] in
/-- The image of two-descent is contained in the kernel of the squareclass norm. -/
theorem shortTwoDescent_norm_one (P : (shortCurve A B).Point) :
    squareClassNorm F (AdjoinRoot (shortCubic A B)) (shortTwoDescent A B P).toMul = 1 := by
  cases P with
  | zero =>
    change squareClassNorm F (AdjoinRoot (shortCubic A B)) 1 = 1
    exact map_one _
  | some x y hP =>
    change squareClassNorm F (AdjoinRoot (shortCubic A B))
      (unitSquareClass (shortDescentUnit A B x)) = 1
    rw [squareClassNorm_of_unit, unitSquareClass_eq_one_iff]
    change IsSquare (Algebra.norm F (shortDescentValue A B x))
    rw [shortDescentValue_norm, ← short_nonsingular_equation hP, pow_two]
    exact ⟨y, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The induced map from points modulo doubles also takes values in the norm kernel. -/
theorem shortTwoDescentQuotient_norm_one
    (q : (shortCurve A B).Point ⧸ (nsmulAddMonoidHom (α := (shortCurve A B).Point) 2).range) :
    squareClassNorm F (AdjoinRoot (shortCubic A B)) (shortTwoDescentQuotient A B q).toMul = 1 := by
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  exact shortTwoDescent_norm_one A B P

end TwoDescent

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.shortTwoDescentQuotient_injective
#print axioms LeftToSolve.BSD.shortTwoDescentQuotient_norm_one

/-!
# The cubic algebra for 234446.a1

The coordinate change `(x,y) ↦ (4x - 1, 8y + 4x)` gives a short
Weierstrass equation. Its cubic is irreducible over the rationals because
it has no root modulo 3.
-/

namespace LeftToSolve.BSD.Curve234446

open Polynomial WeierstrassCurve

/-- Integral Weierstrass model of the curve labelled 234446.a1. -/
def curve : WeierstrassCurve.Affine ℚ := ⟨1, -1, 0, -79, 289⟩

instance : curve.IsElliptic := by
  rw [curve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Short Weierstrass model of 234446.a1. -/
abbrev shortModel : WeierstrassCurve.Affine ℚ := shortCurve (-1267) 17230

instance : shortModel.IsElliptic := by
  rw [shortModel.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private noncomputable def integralCubic : ℤ[X] :=
  X ^ 3 + (C (-1267) * X + C 17230)

private theorem eval_integralCubic {R : Type*} [CommRing R] (x : R) :
    integralCubic.eval₂ (Int.castRingHom R) x = x ^ 3 - 1267 * x + 17230 := by
  simp only [integralCubic, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat]
  ring

theorem irreducible_shortCubic : Irreducible (shortCubic (-1267 : ℚ) 17230) := by
  let g := shortCubic (-1267 : ℚ) 17230
  have hg : g.natDegree = 3 := by
    unfold g shortCubic
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact natDegree_linear_le.trans_lt (by omega)
  apply irreducible_of_degree_le_three_of_not_isRoot (p := g)
  · simp [hg]
  intro x hx
  have hxEval : aeval x integralCubic = 0 := by
    change integralCubic.eval₂ (Int.castRingHom ℚ) x = 0
    rw [eval_integralCubic]
    change g.eval x = 0 at hx
    simpa [g, shortCubic, sub_eq_add_neg, add_assoc] using hx
  have hMonic : integralCubic.Monic := by
    unfold integralCubic
    monicity!
  obtain ⟨n, hn, _⟩ := exists_integer_of_is_root_of_monic hMonic hxEval
  rw [hn, aeval_def, eval₂_hom] at hxEval
  have hInt : integralCubic.eval n = 0 :=
    (IsFractionRing.injective ℤ ℚ) (by simpa using hxEval)
  have hMod : integralCubic.eval₂ (Int.castRingHom (ZMod 3)) (n : ZMod 3) = 0 := by
    change integralCubic.eval₂ (Int.castRingHom (ZMod 3))
      ((Int.castRingHom (ZMod 3)) n) = 0
    rw [eval₂_hom, hInt, map_zero]
  have hTest (z : ZMod 3) : integralCubic.eval₂ (Int.castRingHom (ZMod 3)) z ≠ 0 := by
    rw [eval_integralCubic]
    fin_cases z <;> decide
  exact hTest n hMod

instance : Fact (Irreducible (shortCubic (-1267 : ℚ) 17230)) := ⟨irreducible_shortCubic⟩

private def xCoord (x : ℚ) : ℚ := 4 * x - 1

private def yCoord (x y : ℚ) : ℚ := 8 * y + 4 * x

/-- The short and integral equations are equivalent under this change of variables. -/
theorem equation_shortModel (x y : ℚ) :
    curve.Equation x y ↔ shortModel.Equation (xCoord x) (yCoord x y) := by
  simp only [Affine.equation_iff, curve, shortModel, shortCurve, xCoord, yCoord]
  constructor <;> intro h
  · linear_combination 64 * h
  · linear_combination (1 / 64 : ℚ) * h

private theorem nonsingular_shortModel {x y : ℚ} (h : curve.Nonsingular x y) :
    shortModel.Nonsingular (xCoord x) (yCoord x y) :=
  (Affine.equation_iff_nonsingular (W := shortModel)).mp ((equation_shortModel x y).mp h.left)

private theorem vertical_iff_short {x₁ y₁ x₂ y₂ : ℚ} :
    (x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂) ↔
      (xCoord x₁ = xCoord x₂ ∧ yCoord x₁ y₁ = shortModel.negY (xCoord x₂) (yCoord x₂ y₂)) := by
  constructor
  · rintro ⟨rfl, hy⟩
    refine ⟨rfl, ?_⟩
    simp only [Affine.negY, curve, one_mul, sub_zero] at hy
    simp only [Affine.negY, shortCurve, shortModel, yCoord, zero_mul, sub_zero]
    linear_combination 8 * hy
  · rintro ⟨hx, hy⟩
    have h : x₁ = x₂ := by unfold xCoord at hx; linarith only [hx]
    subst x₂
    refine ⟨rfl, ?_⟩
    simp only [Affine.negY, shortCurve, shortModel, yCoord, zero_mul, sub_zero] at hy
    simp only [Affine.negY, curve, one_mul, sub_zero]
    linear_combination (1 / 8 : ℚ) * hy

private theorem slope_short {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : curve.Equation x₁ y₁) (h₂ : curve.Equation x₂ y₂)
    (hn : ¬(x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂)) :
    shortModel.slope (xCoord x₁) (xCoord x₂) (yCoord x₁ y₁) (yCoord x₂ y₂) =
      2 * curve.slope x₁ x₂ y₁ y₂ + 1 := by
  by_cases hx : x₁ = x₂
  · have hY : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx (fun h => hn ⟨hx, h⟩)
    subst x₂
    subst y₂
    have hy := fun h : y₁ = curve.negY x₁ y₁ => hn ⟨rfl, h⟩
    have hy' := fun h : yCoord x₁ y₁ = shortModel.negY (xCoord x₁) (yCoord x₁ y₁) =>
      hn (vertical_iff_short.mpr ⟨rfl, h⟩)
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
    simp only [Affine.negY, shortModel, shortCurve, curve, xCoord, yCoord,
      mul_zero, zero_mul, one_mul, add_zero, sub_zero]
    have hDen : 2 * y₁ + x₁ ≠ 0 := by
      intro h
      apply hy
      simp only [Affine.negY, curve, one_mul, sub_zero]
      linarith only [h]
    have h₁Den : y₁ - (-y₁ - x₁) = 2 * y₁ + x₁ := by ring
    have h₂Den : (8 * y₁ + 4 * x₁) - -(8 * y₁ + 4 * x₁) = 8 * (2 * y₁ + x₁) := by ring
    rw [h₁Den, h₂Den]
    field_simp [hDen]
    ring
  · have hx' : xCoord x₁ ≠ xCoord x₂ := by
      intro h
      apply hx
      unfold xCoord at h
      linarith only [h]
    have hd : xCoord x₁ - xCoord x₂ = 4 * (x₁ - x₂) := by unfold xCoord; ring
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx', hd]
    unfold yCoord
    field_simp [sub_ne_zero.mpr hx]
    ring

private theorem addX_short (x₁ x₂ m : ℚ) :
    shortModel.addX (xCoord x₁) (xCoord x₂) (2 * m + 1) =
      xCoord (curve.addX x₁ x₂ m) := by
  simp only [Affine.addX, shortModel, shortCurve, curve, xCoord]
  ring

private theorem addY_short (x₁ x₂ y₁ m : ℚ) :
    shortModel.addY (xCoord x₁) (xCoord x₂) (yCoord x₁ y₁) (2 * m + 1) =
      yCoord (curve.addX x₁ x₂ m) (curve.addY x₁ x₂ y₁ m) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY]
  rw [addX_short]
  simp only [shortModel, shortCurve, curve, xCoord, yCoord]
  ring

private def pointShort : curve.Point → shortModel.Point
  | .zero => .zero
  | .some x y h => .some (xCoord x) (yCoord x y) (nonsingular_shortModel h)

/-- The coordinate change preserves the group law on rational points. -/
noncomputable def shortModelAddHom : curve.Point →+ shortModel.Point where
  toFun := pointShort
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases h : x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂
    · obtain ⟨hx, hy⟩ := vertical_iff_short.mp h
      rw [Affine.Point.add_of_Y_eq h.1 h.2]
      change 0 = Affine.Point.some _ _ (nonsingular_shortModel h₁) +
        Affine.Point.some _ _ (nonsingular_shortModel h₂)
      rw [Affine.Point.add_of_Y_eq hx hy]
    · have h' := fun hz => h (vertical_iff_short.mpr hz)
      have hm := slope_short h₁.left h₂.left h
      rw [Affine.Point.add_some h]
      change pointShort (Affine.Point.some _ _ _) = Affine.Point.some _ _ (nonsingular_shortModel h₁) +
        Affine.Point.some _ _ (nonsingular_shortModel h₂)
      rw [Affine.Point.add_some h']
      simp only [pointShort, Affine.Point.some.injEq]
      rw [hm]
      exact ⟨(addX_short _ _ _).symm, (addY_short _ _ _ _).symm⟩

private theorem shortModelAddHom_bijective : Function.Bijective shortModelAddHom := by
  constructor
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · change Affine.Point.zero = Affine.Point.some _ _ (nonsingular_shortModel h₂) at h
      cases h
    · change Affine.Point.some _ _ (nonsingular_shortModel h₁) = Affine.Point.zero at h
      cases h
    · change Affine.Point.some _ _ (nonsingular_shortModel h₁) =
        Affine.Point.some _ _ (nonsingular_shortModel h₂) at h
      simp only [Affine.Point.some.injEq, xCoord, yCoord] at h ⊢
      exact ⟨by linarith only [h.1], by linarith only [h.1, h.2]⟩
  · rintro (_ | ⟨X, Y, h⟩)
    · exact ⟨0, rfl⟩
    let x := (X + 1) / 4
    let y := (Y - 4 * x) / 8
    have hx : xCoord x = X := by unfold xCoord x; ring
    have hy : yCoord x y = Y := by unfold yCoord y; ring
    have hOn : curve.Nonsingular x y := by
      apply (Affine.equation_iff_nonsingular (W := curve)).mp
      apply (equation_shortModel x y).mpr
      rw [hx, hy]
      exact h.left
    refine ⟨Affine.Point.some x y hOn, ?_⟩
    change Affine.Point.some _ _ (nonsingular_shortModel hOn) = Affine.Point.some X Y h
    simp only [Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

/-- The original and short models of 234446.a1 have isomorphic rational point groups. -/
noncomputable def shortModelAddEquiv : curve.Point ≃+ shortModel.Point :=
  AddEquiv.ofBijective shortModelAddHom shortModelAddHom_bijective

private theorem shortModel_map_doubles :
    ((nsmulAddMonoidHom (α := curve.Point) 2).range.map shortModelAddEquiv.toAddMonoidHom) =
      (nsmulAddMonoidHom (α := shortModel.Point) 2).range := by
  ext P
  constructor
  · rintro ⟨Q, ⟨R, hR⟩, hQ⟩
    refine ⟨shortModelAddEquiv R, ?_⟩
    change 2 • shortModelAddEquiv R = P
    rw [← map_nsmul]
    exact (congrArg shortModelAddEquiv hR).trans hQ
  · rintro ⟨Q, hQ⟩
    let R := shortModelAddEquiv.symm Q
    refine ⟨2 • R, ⟨R, rfl⟩, ?_⟩
    change shortModelAddEquiv (2 • R) = P
    rw [map_nsmul, shortModelAddEquiv.apply_symm_apply Q]
    exact hQ

/-- The rational point group modulo doubles for the original model. -/
abbrev RationalPointsModDoubles := curve.Point ⧸ (nsmulAddMonoidHom (α := curve.Point) 2).range

/-- The cubic field of 234446.a1. -/
abbrev CubicField := AdjoinRoot (shortCubic (-1267 : ℚ) 17230)

/-- The two-descent map on the original model of 234446.a1 modulo doubles. -/
noncomputable def twoDescent : RationalPointsModDoubles → Additive (UnitSquareClasses CubicField) :=
  shortTwoDescentQuotient (-1267 : ℚ) 17230 ∘
    QuotientAddGroup.congr _ _ shortModelAddEquiv shortModel_map_doubles

/-- The two-descent map on 234446.a1 modulo doubles is injective. -/
theorem twoDescent_injective : Function.Injective twoDescent :=
  (shortTwoDescentQuotient_injective (-1267 : ℚ) 17230).comp
    (QuotientAddGroup.congr _ _ shortModelAddEquiv shortModel_map_doubles).injective

/-- The two-descent map for 234446.a1 has image in the norm kernel. -/
theorem twoDescent_norm_one (P : RationalPointsModDoubles) :
    squareClassNorm ℚ CubicField (twoDescent P).toMul = 1 := by
  exact shortTwoDescentQuotient_norm_one (-1267 : ℚ) 17230 _

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.twoDescent_injective
#print axioms LeftToSolve.BSD.Curve234446.twoDescent_norm_one
