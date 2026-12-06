import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace SectoresIguales

theorem varianza_de_contraccion (m r d : ℝ) :
    m*(m-1)*r*(r-1) + (d+m+r-2)*m*r - (m*r)^2 = m*r*(d-1) := by
  ring

theorem cociente_central (m r A h : ℝ) :
    (m-h)*(r-h)*(A-h) - h*(A-r-h)*(A-m-h) =
      (A-2*h)*(m*r-h*(A-h)) := by
  ring

theorem denominador_de_curvatura (m r A h : ℝ) (hc : h*(A-h) = m*r) :
    h*(A-r-h)*(A-m-h) = m*r*(A-m-r) := by
  calc
    _ = (h*(A-h))*(A-h-m-r)+h*(m*r) := by ring
    _ = m*r*(A-m-r) := by rw [hc]; ring

theorem correccion_cuadratica (m r A : ℝ) :
    (m*r)*A-(m+r)*(m*r) = m*r*(A-m-r) := by
  ring

theorem determinante_parcial (j : ℝ) :
    1-j*j = -(j^2-1) := by
  ring

end SectoresIguales
