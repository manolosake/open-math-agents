import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Desigualdades escalares de las paridades y de los códigos de ocupación
Los supuestos de comparación de probabilidades, varianza y tratamiento LOCC
se demuestran en el texto. Este archivo formaliza sus pasos algebraicos.
-/
namespace ParidadesYCodigos

theorem dos_colas (D lA lN uA uC : ℝ) (hD : 1 ≤ D)
    (hA : lA ≤ uA) (hC : lN ≤ 1 - uC) (hsep : (D - 1)*uA ≤ uC) :
    (D - 1)*lA + lN ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hD)
  linarith

theorem hueco_hellinger (r x z : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hz : 0 ≤ z) (hx : 1 ≤ x) (h : 4*(1-r) ≤ 5*r) :
    1/(5*(z+1)) ≤ r*x/(4*(1-r)*z+2*r*x) := by
  have hden : 0 < 4*(1-r)*z+2*r*x := by
    have hnon := mul_nonneg (show 0 ≤ 4*(1-r) by linarith) hz
    have hpos := mul_pos (show 0 < 2*r by linarith) (show 0 < x by linarith)
    linarith
  apply (div_le_div_iff₀ (by positivity) hden).2
  have hz1 := mul_le_mul_of_nonneg_right h hz
  have hz2 := mul_nonneg (mul_nonneg hr.le hz) (sub_nonneg.mpr hx)
  have hrx := mul_pos hr (show 0 < x by linarith)
  nlinarith only [hz1, hz2, hrx]

theorem cuarto_momento (x a : ℝ) (ha : 0 < a) :
    max x 0 ≤ (x+a)^4/a^3 := by
  by_cases hx : x ≤ 0
  · rw [max_eq_right hx]
    positivity
  · have hx0 : 0 ≤ x := le_of_lt (lt_of_not_ge hx)
    rw [max_eq_left hx0]
    apply (le_div_iff₀ (pow_pos ha 3)).2
    have hrest : 0 ≤ x^4+4*x^3*a+6*x^2*a^2+3*x*a^3+a^4 := by positivity
    nlinarith only [hrest]

theorem base_afinidad (a b : ℝ) :
    (1-a*b)^2-(1-a^2)*(1-b^2)=(a-b)^2 := by ring

#print axioms dos_colas
#print axioms hueco_hellinger
#print axioms cuarto_momento
#print axioms base_afinidad
end ParidadesYCodigos

