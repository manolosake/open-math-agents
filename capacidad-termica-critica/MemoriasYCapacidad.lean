import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MemoriasYCapacidad

theorem filtro_separable (k t T S U V : ℝ) :
    (1 + k*t)*(T+t*S) - (k+t)*(V+t*U) =
      (k+t)*(T+S-U-V) + (t-1)*((k-1)*(T-U)+(t+1)*(k*S-U)) := by ring

theorem presupuesto_filtro (t T S U V : ℝ) (h : V+U ≤ T+S) :
    V+t*U-(T+t*S) ≤ (t-1)*(U-S) := by linarith

theorem compresion_suma (d k y : ℝ) :
    ((k*d-1)*y + (d-k)) + ((d-k)*y+k*d-1) = (k+1)*(d-1)*(y+1) := by ring

theorem compresion_diferencia (d k y : ℝ) :
    ((k*d-1)*y + (d-k)) - ((d-k)*y+k*d-1) = (k-1)*(d+1)*(y-1) := by ring

theorem diferencia_dimensiones (d : ℝ) (hd : 1 ≤ d) :
    (2*d-1)/(2*d+1) - (d-1)/(d+1) = 2*d/((2*d+1)*(d+1)) := by
  field_simp [show 2*d+1 ≠ 0 by linarith, show d+1 ≠ 0 by linarith]
  ring

theorem producto_dimensiones (d : ℝ) (hd : 1 ≤ d) :
    1 - (2*d-1)/(2*d+1)*((d-1)/(d+1)) = 3*(2*d)/((2*d+1)*(d+1)) := by
  field_simp [show 2*d+1 ≠ 0 by linarith, show d+1 ≠ 0 by linarith]
  ring

theorem punto_fijo (a b r z : ℝ) (h : 1-a*b=3*(b-a)) :
    a*r+z-b*r*(1+z*a*r) = z*(1-r^2) - (b-a)*r*(1-3*z*r) := by
  linear_combination z*r^2*h

theorem parcial_noventa :
    ((2*(9/10:ℝ)-1)/(2*(9/10:ℝ)+1))/((2-1)/(2+1))=6/7 := by norm_num

theorem memoria_noventa :
    (2*(6/7:ℝ))/(1-(6/7:ℝ)^2)=84/13 := by norm_num

theorem deficit_de_control (d y : ℝ) :
    (d*d*y-d) - y*(d*d-d*y) = d*(y^2-1) := by ring

theorem crecimiento_ocho :
    2*((8-1:ℝ)/(8+1))/((64-1)/(64+1))=130/81 := by norm_num

end MemoriasYCapacidad
