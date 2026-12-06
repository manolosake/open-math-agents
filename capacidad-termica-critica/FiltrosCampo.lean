import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CapacidadOptica.FiltrosCampo

theorem determinante_de_transicion
    (f0 f1 conjG0 conjG1 conjU0 conjU1 v0 v1 : ℝ) :
    (f0*conjG0 + f1*conjG1)*(conjU0*v0 + conjU1*v1) -
      (f0*conjU0 + f1*conjU1)*(conjG0*v0 + conjG1*v1) =
        (f0*v1-f1*v0)*(conjG0*conjU1-conjG1*conjU0) := by
  ring

theorem ground_deficit (a b c d : ℝ) :
    (a*c+b*d)^2 - (a^2+b^2)*(c^2+d^2) = -(a*d-b*c)^2 := by
  ring

theorem varianza_condicionada (p x y : ℝ) :
    p*x^2 + (1-p)*y^2 - (p*x+(1-p)*y)^2 =
      p*(1-p)*(x-y)^2 := by
  ring

theorem ejemplo_doble_seleccion (m : ℝ) (hn : m ≠ 0) :
    m^2 * ((1/m)*(1/m)) = 1 := by
  field_simp
  ring

end CapacidadOptica.FiltrosCampo
