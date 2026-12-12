import OMAStatements.S_mo_496929
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_496929

namespace OMA.FrameChange

variable {A : Type} [CommRing A]

private lemma forms (Ω : SkewHerm2 A) :
    c2Form Ω = pfaffian4 (realifyU2 Ω) ∧
    2 * (c1Form Ω * c1Form Ω - 2 * c2Form Ω) = negTraceSq4 (realifyU2 Ω) := by
  constructor <;> simp only [c1Form, c2Form, pfaffian4, negTraceSq4, realifyU2] <;> ring

private def trIm (X : Mat2Cx A) := X.m00.im + X.m11.im

private def det (X : Mat2Cx A) : Cx A :=
  let p := cxMul X.m00 X.m11
  let q := cxMul X.m01 X.m10
  ⟨p.re - q.re, p.im - q.im⟩

private lemma detForm (Ω : SkewHerm2 A) :
    c2Form Ω = -(det (skewHerm2ToMat Ω)).re := by
  simp only [c2Form, det, skewHerm2ToMat, cxMul]
  ring

private lemma cyclic (X Y : Mat2Cx A) : trIm (mat2Mul X Y) = trIm (mat2Mul Y X) := by
  simp only [trIm, mat2Mul, cxMul, cxAdd]
  ring

set_option maxHeartbeats 1200000 in
private lemma assoc (X Y Z : Mat2Cx A) :
    mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) := by
  simp only [mat2Mul, cxMul, cxAdd, Mat2Cx.mk.injEq, Cx.mk.injEq]
  repeat' first | constructor | ring1

set_option maxHeartbeats 1200000 in
private lemma detMul (X Y : Mat2Cx A) :
    det (mat2Mul X Y) = cxMul (det X) (det Y) := by
  simp only [det, mat2Mul, cxMul, cxAdd, Cx.mk.injEq]
  constructor <;> ring

set_option maxHeartbeats 1200000 in
private lemma skew (U : Mat2Cx A) (Ω : SkewHerm2 A) :
    skewHerm2ToMat (conjU2 U Ω) = mat2Mul (mat2Mul U (skewHerm2ToMat Ω)) (mat2Adj U) := by
  simp only [skewHerm2ToMat, conjU2, mat2Mul, mat2Adj, cxConj, cxMul, cxAdd,
    Mat2Cx.mk.injEq, Cx.mk.injEq]
  repeat' first | constructor | ring1

private lemma keepTrace (U X : Mat2Cx A) (h : IsUnitary2 U) :
    trIm (mat2Mul (mat2Mul U X) (mat2Adj U)) = trIm X := by
  rw [cyclic, ← assoc, h.1]
  simp [trIm, mat2One, mat2Mul, cxAdd, cxMul]

private lemma keepDet (U X : Mat2Cx A) (h : IsUnitary2 U) :
    det (mat2Mul (mat2Mul U X) (mat2Adj U)) = det X := by
  rw [detMul, detMul]
  have move (a b c : Cx A) : cxMul (cxMul a b) c = cxMul (cxMul c a) b := by
    simp only [cxMul, Cx.mk.injEq]
    constructor <;> ring
  rw [move, ← detMul, h.1]
  simp [det, mat2One, cxMul]

end OMA.FrameChange

open OMA.FrameChange

theorem OMA.solution : type_of% @OMA.S_mo_496929.main := by
  refine ⟨fun _ _ Ω => forms Ω, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ Ω
    simp only [c1Form, p1Form, realifyU2, pfaffian4]
    ring
  · intro A _ U Ω h
    have t : c1Form (conjU2 U Ω) = c1Form Ω := by
      change -trIm (skewHerm2ToMat (conjU2 U Ω)) = -trIm (skewHerm2ToMat Ω)
      rw [skew, keepTrace U _ h]
    have d : c2Form (conjU2 U Ω) = c2Form Ω := by
      rw [detForm, detForm Ω, skew, keepDet U _ h]
    refine ⟨skew U Ω, t, d, ?_, ?_⟩
    · rw [← (forms _).1, ← (forms Ω).1, d]
    · rw [← (forms _).2, ← (forms Ω).2, t, d]
  · intro σ χ η h
    unfold apsC1Sq
    push_cast
    linarith
  · intro σ₁ σ₂ χ₁ χ₂ η₁ η₂ h
    unfold apsC1Sq
    push_cast
    linarith
  · intro σ χ n h
    unfold apsC1Sq at h
    have k : 3 * (3 * (σ : ℚ) + 2 * χ - n) = 2 := by linarith
    have e : (3 : ℤ) * (3 * σ + 2 * χ - n) = 2 := by exact_mod_cast k
    omega
