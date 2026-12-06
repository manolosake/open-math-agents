import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SondasPosteriores

theorem gasto_condicional (p prefijo sonda : ℝ) :
    (1-p)*prefijo + p*(prefijo+sonda) = prefijo + p*sonda := by
  ring

theorem signo_doble (a b c d : ℝ) :
    ((a+b+c+d) + (a+b-c-d) - (a-b+c-d) - (a-b-c+d))/4 = b := by
  ring

theorem saldo_con_reserva (oferta uso reserva perdida : ℝ)
    (hs : reserva + perdida < oferta - uso) :
    uso + reserva < oferta - perdida := by
  linarith

end SondasPosteriores
