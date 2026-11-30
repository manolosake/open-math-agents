import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Identidades escalares de la nota. Las pruebas de los protocolos y de los límites están en el texto. -/
namespace EleccionDelPar

/-- Las variables de bit y fase tienen el mismo parámetro en el borde separable. -/
theorem dualidad (p q : ℝ) (hq : q ≠ 1) :
    (1 - 2*p) - q/(1-q) = (2*(1-p)*(1-q)-1)/(1-q) := by
  have h : 1-q ≠ 0 := by intro hz; apply hq; linarith
  field_simp [h]
  ring

/-- Las salidas ponderadas del ejemplo de tres copias están en la misma escala. -/
theorem elegir_tres : (4/5:ℝ)+4/9 = 56/45 := by norm_num

/-- Por encima del umbral del filtro interior, el óptimo en s=C/H se verifica por un cuadrado. -/
theorem filtro_interior (C H L u : ℝ) (hH : 0 < H) :
    C^2/H - L - (2*C*u - H*u^2 - L) = (H*u-C)^2/H := by
  field_simp [ne_of_gt hH]
  ring

/-- Cuando C ≥ H, ningún filtro de amplitud entre cero y uno supera al de amplitud uno. -/
theorem filtro_sin_atenuar (C H L u : ℝ) (hH : 0 ≤ H)
    (hC : H ≤ C) (hu1 : u ≤ 1) :
    2*C*u-H*u^2-L ≤ 2*C-H-L := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hC)
  have h₂ := mul_nonneg hH (sq_nonneg (1-u))
  nlinarith

/-- El segundo momento de la razón binaria controla el cambio de ley del historial. -/
theorem segundo_momento (p q : ℝ) (hq : 0 < q) (hu : q < 1) :
    p^2/q+(1-p)^2/(1-q) = 1+(p-q)^2/(q*(1-q)) := by
  have h : 1-q ≠ 0 := by linarith
  field_simp [h, ne_of_gt hq]
  ring

/-- La identidad para dos grupos, extendible por inducción a la probabilidad de un único fallo. -/
theorem fallo_unico (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (1-a)*b + (1-b)*a ≤ 1-a*b := by
  have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  nlinarith

/-- Cociente de los extremos de orden para las dos configuraciones ópticas. -/
theorem cociente_optico (c l : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hl : 0 ≤ l) (hl1 : l < 1) :
    ((1+c)/(1+l)-(1-c)/(1-l))/((1+c)/(1+l)+(1-c)/(1-l)) = (c-l)/(1-c*l) := by
  have h₁ : 1+l ≠ 0 := by linarith
  have h₂ : 1-l ≠ 0 := by linarith
  have h₃ : 1-c*l ≠ 0 := by
    have h := mul_nonneg hc (sub_nonneg.mpr (le_of_lt hl1))
    intro hzero
    nlinarith
  have ha : 0 < (1+c)/(1+l) := div_pos (by linarith) (by linarith)
  have hb : 0 < (1-c)/(1-l) := div_pos (by linarith) (by linarith)
  apply (div_eq_div_iff (ne_of_gt (add_pos ha hb)) h₃).mpr
  field_simp [h₁, h₂]
  ring

end EleccionDelPar
