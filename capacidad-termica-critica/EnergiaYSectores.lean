import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Identidades escalares de los dos cuadernos. Las hipótesis de simulación,
la destilación y los límites operacionales se demuestran en los manuscritos. -/
namespace EnergiaYSectores

theorem ruido_compuesto (t δ : ℝ) (ht : t ≠ 0) :
    t * ((1/t-1) + (1-δ)) = 1-t*δ := by
  field_simp
  ring

/-- Una cota cuadrática al margen dividido por dos conserva un cuarto de la constante. -/
theorem margen_mitad (c δ q s : ℝ)
    (hq : c*(δ/2)^2 ≤ q) (hs : q ≤ s) :
    (c/4)*δ^2 ≤ s := by
  calc
    (c/4)*δ^2 = c*(δ/2)^2 := by ring
    _ ≤ q := hq
    _ ≤ s := hs

/-- La holgura cubre todas las peticiones, incluidos los pilotos. -/
theorem incluir_pilotos (fotones media pilotos desviacion holgura : ℝ)
    (h1 : fotones ≤ media + pilotos + desviacion)
    (h2 : pilotos + desviacion ≤ holgura) :
    fotones ≤ media + holgura := by linarith

/-- La proyección de la estimación de fase y su segundo momento. -/
theorem error_cuadratico (radio correl segundo : ℝ)
    (h : 0 ≤ segundo - 2*correl + radio) :
    2*correl - segundo ≤ radio := by linarith

theorem discrepancia_radio (x z v w : ℝ) (h : x^2+z^2=1) :
    x^2-v^2 = (1-(v^2+w^2))+(w^2-z^2) := by linarith

/-- Identidad local en la integral binomial que cuenta los supervivientes. -/
theorem cociente_supervivientes (n t : ℚ) (h : n-t+1 ≠ 0) :
    t/(n-t+1) = (n+1)/(n-t+1)-1 := by
  field_simp

/-- El promedio de las seis salidas de Pauli sobre una dirección unidad. -/
theorem momento_polarizacion (u v w : ℝ) (h : u^2+v^2+w^2=1) :
    (9 - 2*(u*u+v*v+w*w) + (u^2+v^2+w^2)) = 8 := by
  nlinarith

theorem producto_comparaciones (p q : ℝ) (hp : p ≤ 1) (hq : q ≤ 1) :
    1-p*q ≤ (1-p)+(1-q) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

/-- Una ventaja uniforme y (5) dan al menos orden 1/x bloques. -/
theorem numero_bloques (x b w : ℝ) (hx : 0<x) (hx' : x≤1/2)
    (h : w^2 ≤ 36*b*x/(1-x)) : w^2/(72*x) ≤ b := by
  have pos : 0 < 1-x := by linarith
  have h' := (le_div_iff₀ pos).mp h
  apply (div_le_iff₀ (show 0 < 72*x by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ (1/2:ℝ)-x by linarith)]

end EnergiaYSectores
