-- SPDX-License-Identifier: Apache-2.0
import Mathlib

/-!
# Four independent points on 234446.a1

The points (6,-1), (4,3), (5,-2), and (8,7) on the LMFDB integral model
are linearly independent over the integers. The known rank is four
(https://www.lmfdb.org/EllipticCurve/Q/234446/a/1).
This file gives a self-contained certificate of the algebraic lower bound.

After the coordinate change (x,y) ↦ (4x-1,8y+4x), a tangent slope at a half
of a point (u,v) must be a rational root of a certain monic quartic.
All fifteen nonempty binary sums are obstructed modulo 5, 11, 13, or 17.
The cubic has no rational root, hence there is no rational 2-torsion.
Infinite descent on the sum of the absolute values of four coefficients
then rules out every nontrivial integral relation.
-/

namespace RankCertificate234446

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

private def W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-1267,17230⟩

private instance : W.IsElliptic := by
  rw [W.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def xy : W.Point → Option (ℚ × ℚ)
  | .zero => none
  | .some x y _ => some (x,y)

private theorem tangent_root (Q : W.Point) {u v : ℚ}
    (double : xy ((2 : ℕ) • Q) = some (u,v)) :
    ∃ m : ℚ, m^4 - 6*u*m^2 - 8*v*m - 3*u^2 + 5068 = 0 := by
  cases Q with
  | zero =>
    change xy ((2 : ℕ) • (0 : W.Point)) = some (u,v) at double
    rw [nsmul_zero] at double
    contradiction
  | some x y ns =>
    by_cases hy : y = W.negY x y
    · rw [two_nsmul, Point.add_self_of_Y_eq hy] at double
      contradiction
    · let m := W.slope x x y y
      have hm : m*(2*y) = 3*x^2-1267 := by
        have yn : y ≠ 0 := by intro z; apply hy; simp [z, W, negY]
        dsimp [m]
        rw [slope_of_Y_ne rfl hy]
        simp [W]
        field_simp
        ring
      rw [two_nsmul, Point.add_self_of_Y_ne hy] at double
      change some (W.addX x x m,W.addY x x y m) = some (u,v) at double
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj double)
      refine ⟨m,?_⟩
      simp only [addY,negY,negAddY,addX,W,zero_mul,add_zero,sub_zero]
      linear_combination 4*hm

private noncomputable def quarticPoly (a b c : ℤ) : ℤ[X] := X^4+(C a*X^2+C b*X+C c)

private theorem integral_quartic {a b c : ℤ} {w : ℚ}
    (zero : w^4 + (a:ℚ)*w^2 + (b:ℚ)*w + c = 0) :
    ∃ n : ℤ, n^4+a*n^2+b*n+c = 0 := by
  have monic : (quarticPoly a b c).Monic := by unfold quarticPoly; monicity!
  have eval : (Polynomial.aeval w) (quarticPoly a b c) = 0 := by
    simpa [quarticPoly, add_assoc] using zero
  obtain ⟨n,hn,_⟩ := exists_integer_of_is_root_of_monic monic eval
  refine ⟨n,?_⟩
  change w = (n : ℚ) at hn
  rw [hn] at zero
  exact_mod_cast zero

private theorem no_half (X Y D : ℤ) (hD : D ≠ 0) (p : ℕ)
    (noRoot : ∀ r : ZMod p, r^4 - 6*X*r^2 - 8*Y*r - 3*(X:ZMod p)^2 + 5068*(D:ZMod p)^4 ≠ 0)
    (P : W.Point) (coordinates : xy P = some ((X:ℚ)/D^2,(Y:ℚ)/D^3)) :
    ¬ ∃ Q, (2 : ℕ) • Q = P := by
  rintro ⟨Q,eqn⟩
  obtain ⟨m,hm⟩ := tangent_root Q (eqn ▸ coordinates)
  have nz : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have h := integral_quartic (a := -6*X) (b := -8*Y)
    (c := -3*X^2+5068*D^4) (w := (D:ℚ)*m) (by
      push_cast
      field_simp [nz] at hm
      linear_combination hm)
  obtain ⟨n,hn⟩ := h
  apply noRoot (n:ZMod p)
  have integral : n^4 - 6*X*n^2 - 8*Y*n - 3*X^2 + 5068*D^4 = 0 := by linear_combination hn
  have reduced := congrArg (fun z : ℤ => (z : ZMod p)) integral
  simpa using reduced

private def point (x y : ℚ) (eqn : y^2 = x^3-1267*x+17230) : W.Point :=
  Point.mk (x := x) (y := y) ((W.equation_iff x y).mpr (by
    simpa [W, sub_eq_add_neg] using eqn))

def generator₀ := point 23 16 (by norm_num)
def generator₁ := point 15 40 (by norm_num)
def generator₂ := point 19 4 (by norm_num)
def generator₃ := point 31 88 (by norm_num)

private def select (bit : Bool) (P : W.Point) : W.Point := if bit then P else 0

private def subset (a b c d : Bool) : W.Point :=
  select a generator₀ + select b generator₁ + select c generator₂ + select d generator₃


/- Local obstructions for the fifteen nonempty subsets of the four points. -/
set_option maxRecDepth 5000 in
private theorem subset_not_double (a b c d : Bool)
    (nonempty : a = true ∨ b = true ∨ c = true ∨ d = true) :
    ¬ ∃ Q, (2 : ℕ) • Q = subset a b c d := by
  cases a <;> cases b <;> cases c <;> cases d
  · simp at nonempty
  · exact no_half 31 88 1 (by decide) 11 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 19 4 1 (by decide) 11 (by decide +kernel) _ (by decide +kernel)
  · exact no_half (-1) 136 1 (by decide) 13 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 15 40 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half (-37) 116 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 47 248 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 22 2 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 23 16 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 27 (-52) 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half (-33) 152 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 3 (-116) 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half (-29) (-172) 1 (by decide) 11 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 151 (-712) 3 (by decide) 17 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 211 (-548) 3 (by decide) 13 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 151 (-1808) 1 (by decide) 11 (by decide +kernel) _ (by decide +kernel)

private theorem no_cubic_root (x : ℚ) : x^3-1267*x+17230 ≠ 0 := by
  intro zero
  let f : ℤ[X] := X^3+(C (-1267)*X+C 17230)
  have mf : f.Monic := by dsimp [f]; monicity!
  have ev : aeval x f = 0 := by
    change f.eval₂ (Int.castRingHom ℚ) x = 0
    simp only [f, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat]
    linear_combination zero
  obtain ⟨n, hn, _⟩ := exists_integer_of_is_root_of_monic mf ev
  change x = (n : ℚ) at hn
  rw [hn] at zero
  have integral : n^3-1267*n+17230 = 0 := by exact_mod_cast zero
  have reduced := congrArg (fun z : ℤ => (z : ZMod 3)) integral
  have test : ∀ r : ZMod 3, r^3-1267*r+17230 ≠ 0 := by decide +kernel
  exact test n (by simpa using reduced)

private theorem two_torsion_free {Q : W.Point} (zero : (2 : ℕ) • Q = 0) : Q = 0 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    by_cases hy : y = W.negY x y
    · have yn : y = 0 := by
        simp only [W, negY, zero_mul, sub_zero] at hy
        linarith
      have eqn := (W.equation_iff x y).mp h.1
      rw [yn] at eqn
      simp only [W, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at eqn
      exact (no_cubic_root x (by linarith)).elim
    · rw [two_nsmul, Point.add_self_of_Y_ne hy] at zero
      contradiction

private def combination (a b c d : ℤ) : W.Point :=
  a • generator₀ + b • generator₁ + c • generator₂ + d • generator₃

private def oddBit (a : ℤ) : Bool := decide (a % 2 = 1)

private theorem split_coefficient (a : ℤ) (P : W.Point) :
    a • P = (2 : ℤ) • ((a / 2) • P) + select (oddBit a) P := by
  calc
    a • P = (2*(a/2) + a%2) • P := congrArg (fun n : ℤ => n • P) (by omega)
    _ = _ := by
      rw [add_zsmul, mul_zsmul]
      by_cases h : a%2 = 1
      · simp [select, oddBit, h]
      · have hz : a%2 = 0 := by omega
        simp [select, oddBit, hz]

private theorem splitting (a b c d : ℤ) :
    combination a b c d = (2 : ℤ) • combination (a/2) (b/2) (c/2) (d/2) +
      subset (oddBit a) (oddBit b) (oddBit c) (oddBit d) := by
  unfold combination subset
  conv_lhs =>
    rw [split_coefficient a generator₀, split_coefficient b generator₁,
      split_coefficient c generator₂, split_coefficient d generator₃]
  simp only [two_zsmul]
  abel

private theorem divide_relation (a b c d : ℤ) (rel : combination a b c d = 0) :
    a%2 = 0 ∧ b%2 = 0 ∧ c%2 = 0 ∧ d%2 = 0 ∧
    combination (a/2) (b/2) (c/2) (d/2) = 0 := by
  let Q := combination (a/2) (b/2) (c/2) (d/2)
  let S := subset (oddBit a) (oddBit b) (oddBit c) (oddBit d)
  have zero : (2 : ℤ) • Q + S = 0 := (splitting a b c d).symm.trans rel
  have hS : S = -((2 : ℤ) • Q) := by
    calc
      S = -((2 : ℤ) • Q) + ((2 : ℤ) • Q + S) := by abel
      _ = _ := by rw [zero, add_zero]
  have isdouble : ∃ R : W.Point, (2 : ℕ) • R = S := by
    refine ⟨-Q, ?_⟩
    rw [hS, two_nsmul, two_zsmul]
    abel
  have none : ¬ (oddBit a = true ∨ oddBit b = true ∨ oddBit c = true ∨ oddBit d = true) :=
    fun h => subset_not_double _ _ _ _ h isdouble
  simp only [oddBit, decide_eq_true_eq] at none
  have even : a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 := by omega
  obtain ⟨ha,hb,hc,hd⟩ := even
  refine ⟨ha,hb,hc,hd,two_torsion_free ?_⟩
  rw [two_nsmul]
  simpa [Q, S, subset, oddBit, select, ha, hb, hc, hd, two_zsmul] using zero

private theorem smaller_relation (a b c d : ℤ)
    (ha : a%2=0) (hb : b%2=0) (hc : c%2=0) (hd : d%2=0)
    (nonzero : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0)) :
    (a/2).natAbs+(b/2).natAbs+(c/2).natAbs+(d/2).natAbs <
      a.natAbs+b.natAbs+c.natAbs+d.natAbs := by
  have absHalf (n : ℤ) (even : n%2=0) : n.natAbs = 2*(n/2).natAbs := by
    calc
      n.natAbs = (2*(n/2)).natAbs := congrArg Int.natAbs (by omega)
      _ = _ := by rw [Int.natAbs_mul]; rfl
  have pos : 0 < a.natAbs+b.natAbs+c.natAbs+d.natAbs := by
    by_contra! h
    have az : a.natAbs=0 := by omega
    have bz : b.natAbs=0 := by omega
    have cz : c.natAbs=0 := by omega
    have dz : d.natAbs=0 := by omega
    exact nonzero ⟨by simpa using az,by simpa using bz,by simpa using cz,by simpa using dz⟩
  have ha' := absHalf a ha
  have hb' := absHalf b hb
  have hc' := absHalf c hc
  have hd' := absHalf d hd
  omega

private theorem relation_trivial (a b c d : ℤ) (rel : combination a b c d = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  by_cases done : a=0 ∧ b=0 ∧ c=0 ∧ d=0
  · exact done
  · obtain ⟨ha,hb,hc,hd,half⟩ := divide_relation a b c d rel
    have smaller := smaller_relation a b c d ha hb hc hd done
    obtain ⟨A,B,C,D⟩ := relation_trivial (a/2) (b/2) (c/2) (d/2) half
    omega
termination_by a.natAbs+b.natAbs+c.natAbs+d.natAbs
decreasing_by assumption

/-- The four displayed points are linearly independent over the integers. -/
theorem independent : LinearIndependent ℤ ![generator₀,generator₁,generator₂,generator₃] := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have rel : combination (f 0) (f 1) (f 2) (f 3) = 0 := by
    simpa [Fin.sum_univ_succ, combination, add_assoc] using h
  obtain ⟨h0,h1,h2,h3⟩ := relation_trivial _ _ _ _ rel
  fin_cases i <;> assumption

/-- Integral Weierstrass model of the curve labelled 234446.a1. -/
def curve : WeierstrassCurve.Affine ℚ := ⟨1, -1, 0, -79, 289⟩

instance : curve.IsElliptic := by
  rw [curve.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def xCoord (x : ℚ) : ℚ := 4 * x - 1

private def yCoord (x y : ℚ) : ℚ := 8 * y + 4 * x

/-- The short and integral equations are equivalent under this change of variables. -/
theorem equation_W (x y : ℚ) :
    curve.Equation x y ↔ W.Equation (xCoord x) (yCoord x y) := by
  simp only [Affine.equation_iff, curve, W, xCoord, yCoord]
  constructor <;> intro h
  · linear_combination 64 * h
  · linear_combination (1 / 64 : ℚ) * h

private theorem nonsingular_W {x y : ℚ} (h : curve.Nonsingular x y) :
    W.Nonsingular (xCoord x) (yCoord x y) :=
  (Affine.equation_iff_nonsingular (W := W)).mp ((equation_W x y).mp h.left)

private theorem vertical_iff_short {x₁ y₁ x₂ y₂ : ℚ} :
    (x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂) ↔
      (xCoord x₁ = xCoord x₂ ∧ yCoord x₁ y₁ = W.negY (xCoord x₂) (yCoord x₂ y₂)) := by
  constructor
  · rintro ⟨rfl, hy⟩
    refine ⟨rfl, ?_⟩
    simp only [Affine.negY, curve, one_mul, sub_zero] at hy
    simp only [Affine.negY, W, yCoord, zero_mul, sub_zero]
    linear_combination 8 * hy
  · rintro ⟨hx, hy⟩
    have h : x₁ = x₂ := by unfold xCoord at hx; linarith only [hx]
    subst x₂
    refine ⟨rfl, ?_⟩
    simp only [Affine.negY, W, yCoord, zero_mul, sub_zero] at hy
    simp only [Affine.negY, curve, one_mul, sub_zero]
    linear_combination (1 / 8 : ℚ) * hy

private theorem slope_short {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : curve.Equation x₁ y₁) (h₂ : curve.Equation x₂ y₂)
    (hn : ¬(x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂)) :
    W.slope (xCoord x₁) (xCoord x₂) (yCoord x₁ y₁) (yCoord x₂ y₂) =
      2 * curve.slope x₁ x₂ y₁ y₂ + 1 := by
  by_cases hx : x₁ = x₂
  · have hY : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx (fun h => hn ⟨hx, h⟩)
    subst x₂
    subst y₂
    have hy := fun h : y₁ = curve.negY x₁ y₁ => hn ⟨rfl, h⟩
    have hy' := fun h : yCoord x₁ y₁ = W.negY (xCoord x₁) (yCoord x₁ y₁) =>
      hn (vertical_iff_short.mpr ⟨rfl, h⟩)
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
    simp only [Affine.negY, W, curve, xCoord, yCoord,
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
    W.addX (xCoord x₁) (xCoord x₂) (2 * m + 1) =
      xCoord (curve.addX x₁ x₂ m) := by
  simp only [Affine.addX, W, curve, xCoord]
  ring

private theorem addY_short (x₁ x₂ y₁ m : ℚ) :
    W.addY (xCoord x₁) (xCoord x₂) (yCoord x₁ y₁) (2 * m + 1) =
      yCoord (curve.addX x₁ x₂ m) (curve.addY x₁ x₂ y₁ m) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY]
  rw [addX_short]
  simp only [W, curve, xCoord, yCoord]
  ring

private def pointShort : curve.Point → W.Point
  | .zero => .zero
  | .some x y h => .some (xCoord x) (yCoord x y) (nonsingular_W h)

/-- The coordinate change preserves the group law on rational points. -/
noncomputable def WAddHom : curve.Point →+ W.Point where
  toFun := pointShort
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases h : x₁ = x₂ ∧ y₁ = curve.negY x₂ y₂
    · obtain ⟨hx, hy⟩ := vertical_iff_short.mp h
      rw [Affine.Point.add_of_Y_eq h.1 h.2]
      change 0 = Affine.Point.some _ _ (nonsingular_W h₁) +
        Affine.Point.some _ _ (nonsingular_W h₂)
      rw [Affine.Point.add_of_Y_eq hx hy]
    · have h' := fun hz => h (vertical_iff_short.mpr hz)
      have hm := slope_short h₁.left h₂.left h
      rw [Affine.Point.add_some h]
      change pointShort (Affine.Point.some _ _ _) = Affine.Point.some _ _ (nonsingular_W h₁) +
        Affine.Point.some _ _ (nonsingular_W h₂)
      rw [Affine.Point.add_some h']
      simp only [pointShort, Affine.Point.some.injEq]
      rw [hm]
      exact ⟨(addX_short _ _ _).symm, (addY_short _ _ _ _).symm⟩


private def integralPoint (x y : ℚ) (h : curve.Equation x y) : curve.Point :=
  Point.mk (x := x) (y := y) h

/-- Points on the integral model, in the order of the local obstruction table. -/
def generators : Fin 4 → curve.Point :=
  ![integralPoint 6 (-1) (by norm_num [curve, equation_iff]),
    integralPoint 4 3 (by norm_num [curve, equation_iff]),
    integralPoint 5 (-2) (by norm_num [curve, equation_iff]),
    integralPoint 8 7 (by norm_num [curve, equation_iff])]

/-- A rank-four lower bound for the integral model of 234446.a1. -/
theorem integral_independent : LinearIndependent ℤ generators := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have points (j : Fin 4) :
      WAddHom (generators j) = ![generator₀,generator₁,generator₂,generator₃] j := by
    change pointShort (generators j) = _
    fin_cases j <;>
      norm_num [generators, pointShort, integralPoint, generator₀, generator₁,
        generator₂, generator₃, point, Point.mk, xCoord, yCoord]
  have img := congrArg WAddHom h
  rw [map_sum, map_zero] at img
  simp_rw [map_zsmul, points] at img
  exact Fintype.linearIndependent_iff.mp independent f img i

end RankCertificate234446

#print axioms RankCertificate234446.integral_independent
