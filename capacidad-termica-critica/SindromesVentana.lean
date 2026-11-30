import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Identidades escalares de «Síndromes, fidelidad óptima y la ventana crítica
de destilación». Las hipótesis analíticas y la implementación LOCC se estudian
en el texto. -/
namespace SindromesVentana

theorem numerador_complementario (D r t : ℝ) :
    (D * t + 1) * (r + t) - (r * t + 1) * (D + t) =
      (D - r) * (t - 1) * (t + 1) := by
  ring

theorem comparar_pareja {D r t : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hrD : r ≤ D) (ht : 1 ≤ t) :
    (r * t + 1) / (D * (r + t)) ≤ (D * t + 1) / (D * (D + t)) := by
  have ht0 : 0 < t := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hid := numerador_complementario D r t
  have hsign : 0 ≤ (D - r) * (t - 1) * (t + 1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hrD) (sub_nonneg.mpr ht)) (by linarith)
  have hterms : (r * t + 1) * (D + t) ≤ (D * t + 1) * (r + t) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hterms (le_of_lt hD)]

theorem umbral_noventa {v : ℝ} (hv : 0 ≤ v) :
    (9 : ℝ) / 10 ≤ (2 * v + 1) / (2 * (v + 2)) ↔ 13 ≤ v := by
  rw [le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem truncar_verosimilitud {p eps e a b pos neg : ℝ}
    (he : 0 ≤ e) (h0 : a ≤ b) (hA : p * (1 - eps) ≤ e * a + pos)
    (hB : b ≤ e * (p * eps) + neg) :
    p * (1 - eps - e ^ 2 * eps) ≤ pos + e * neg := by
  have hab := mul_le_mul_of_nonneg_left h0 he
  have hbb := mul_le_mul_of_nonneg_left hB he
  nlinarith

theorem ganancia_de_tres : (5 : ℚ) / 9 * (6 / 5) + 4 / 9 = 10 / 9 := by norm_num

#print axioms comparar_pareja
#print axioms umbral_noventa
#print axioms truncar_verosimilitud
#print axioms ganancia_de_tres

end SindromesVentana
