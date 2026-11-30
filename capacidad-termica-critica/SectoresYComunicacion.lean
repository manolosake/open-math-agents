import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Identidades de la nota sobre sectores y comunicación

Lean y Mathlib 4.20.0. Las hipótesis de los lemas de esperanza proceden de
la razón de pesos en el texto. Las conversiones LOCC son pruebas analíticas.
Reproducir desde un proyecto Mathlib: lake env lean -DwarningAsError=true SectoresYComunicacion.lean
-/
namespace SectoresYComunicacion

theorem momento_condicional (d m r j : ℝ) :
    (m-j)*(r-j)+j*(d+m+r-1-j) = m*r+j*(d-1) := by ring

theorem esperanza_inferior (A m r u e : ℝ) (hA : 0 < A) (hu : 0 ≤ u)
    (hm : 0 ≤ m+r) (h : u*(m*r-(m+r)*e)/A ≤ e) :
    u*m*r/(A+u*(m+r)) ≤ e := by
  have hden : 0 < A+u*(m+r) := add_pos_of_pos_of_nonneg hA (mul_nonneg hu hm)
  apply (div_le_iff₀ hden).2
  nlinarith only [(div_le_iff₀ hA).1 h]

theorem cociente_de_pesos (A m r j : ℝ) (hA : 0 < A) (hjA : j < A)
    (hj : 0 ≤ j) (hm : m ≤ A) (hjm : j ≤ m) (hr : 0 ≤ r) :
    (m-j)*(r-j)/(A-j) ≤ m*r/A := by
  apply (div_le_div_iff₀ (sub_pos.mpr hjA) hA).2
  have h1 := mul_nonneg (mul_nonneg hj hr) (sub_nonneg.mpr hm)
  have h2 := mul_nonneg (mul_nonneg hA.le hj) (sub_nonneg.mpr hjm)
  nlinarith only [h1,h2]

theorem costo_de_parejas (a l b : ℝ) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hb : a+2*l ≤ b) : 8*a*l ≤ b^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ b+(a+2*l) by linarith)
  nlinarith only [sq_nonneg (a-2*l),hp]

theorem amplificacion_y_perdida (t δ : ℝ) (ht : t ≠ 0) :
    t*(1/t-1+1-δ)=1-t*δ := by
  field_simp [ht]

theorem division_binaria (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a/(a+b)*(1/a)+b/(a+b)*(1/b)=2/(a+b) := by
  field_simp [ne_of_gt ha,ne_of_gt hb, ne_of_gt (add_pos ha hb)]
  ring

theorem masa_de_dos_fotones :
    (3:ℚ)*(1/2)^2/(3/2)^4*(1-1/3)*(1+2/2) = 16/81 := by norm_num

#print axioms momento_condicional
#print axioms esperanza_inferior
#print axioms cociente_de_pesos
#print axioms costo_de_parejas
#print axioms amplificacion_y_perdida
#print axioms division_binaria
#print axioms masa_de_dos_fotones
end SectoresYComunicacion
