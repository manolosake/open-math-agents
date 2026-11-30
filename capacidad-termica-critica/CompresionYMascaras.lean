import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Comprobaciones escalares para la comparación gaussiana y los síndromes.
Los resultados sobre estados, probabilidad condicional y códigos se prueban en el PDF. -/
namespace CompresionYMascaras

/-- El posterior en la dirección de un autovector de la precisión de la medida. -/
theorem orden_posterior (t m : ℝ) (ht : 0 < t) (hu : t ≤ 1) (hm : 0 ≤ m) :
    t / (1+m) ≤ t / (1+t*m) ∧ t / (1+t*m) ≤ 1 / (1+m) := by
  have h1 : 0 < 1+m := by linarith
  have h2 : 0 < 1+t*m := by positivity
  constructor
  · apply (div_le_div_iff₀ h1 h2).mpr
    have h3 := mul_nonneg (mul_nonneg (le_of_lt ht) hm) (sub_nonneg.mpr hu)
    nlinarith
  · apply (div_le_div_iff₀ h2 h1).mpr
    nlinarith

/-- Probabilidades del canal binario después de revelar el bit de error piloto. -/
theorem sesgo_complementario (x : ℝ) (h : 0 ≤ x) :
    (1 - 2*((1-x)/3))/(1-(1-x)/3) = (1+2*x)/(2+x) := by
  have h1 : 1-(1-x)/3 ≠ 0 := by linarith
  have h2 : 2+x ≠ 0 := by linarith
  apply (div_eq_div_iff h1 h2).mpr
  ring

/-- La hipótesis para dominar el experimento por borrados. -/
theorem umbral_de_borrado (x : ℝ) (h : 0 ≤ x) :
    (1+2*x)/(2+x) ≤ 2*((1-x)/3) ↔ 2*x^2+8*x ≤ 1 := by
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 2+x)]
  constructor <;> intro h' <;> nlinarith

/-- Segundo momento de la razón entre dos Bernoulli de parámetros complementarios. -/
theorem momento_bernoulli (g : ℝ) (hg : 0 < g) (hu : g < 1) :
    (1-g)^2/g + g^2/(1-g) = 1+(2*g-1)^2/(g*(1-g)) := by
  have hg0 : g ≠ 0 := ne_of_gt hg
  have hg1 : 1-g ≠ 0 := by linarith
  field_simp [hg0, hg1]
  ring

/-- La penalización por cambiar la ley de revelación es cuadrática en x. -/
theorem coste_adaptativo (x : ℝ) (h : 0 ≤ x) (hu : x < 1) :
    let g := (1+2*x)/(2+x)
    (2*g-1)^2/(g*(1-g)) = 9*x^2/((1+2*x)*(1-x)) := by
  dsimp
  have h1 : 2+x ≠ 0 := by linarith
  have h2 : 1+2*x ≠ 0 := by linarith
  have h3 : 1-x ≠ 0 := by linarith
  have h4 : 1-(1+2*x)/(2+x) = (1-x)/(2+x) := by
    field_simp [h1]
    ring
  rw [h4]
  field_simp [h1, h2, h3]
  ring

end CompresionYMascaras
