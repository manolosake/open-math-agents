import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FlujosYSenal

theorem saldo_positivo (oferta demanda realOferta : ℝ)
    (h : demanda < oferta) (conserva : oferta ≤ realOferta) :
    0 < realOferta - demanda := by linarith

theorem extension (k N u : ℝ) :
    k * (N^2 + u) ≤ N*(k*N+1) ↔ k*u ≤ N := by
  constructor <;> intro h <;> linarith only [h, mul_add k (N^2) u,
    show N*(k*N+1)=k*N^2+N by ring]

theorem diferencia_fisher (x g w : ℝ) (hw : w^2=1) :
    (x-g*w)^2 = x^2-2*g*(x*w)+g^2 := by
  calc
    _ = x^2-2*g*(x*w)+g^2*w^2 := by ring
    _ = _ := by rw [hw]; ring

theorem perdida_relativa (entrada salida perdida c : ℝ)
    (hc : 0 ≤ c) (h : entrada - salida = perdida) (h' : c*salida ≤ perdida) :
    salida ≤ entrada / (1+c) := by
  apply (le_div_iff₀ (show 0 < 1+c by linarith)).2
  linarith only [h,h',show salida*(1+c)=salida+c*salida by ring]

theorem fisher_dos_modos (N : ℝ) (h : 0 < N) :
    1/(2*(N+1/4)*N) + (N+1/2)/(2*N^2*(N+1/4)) = 1/N^2 := by
  field_simp [ne_of_gt h, show N+1/4 ≠ 0 by linarith]
  ring

theorem ventana (s : ℝ) (h : 2 < s) :
    s-(s-1)*((s-2)/(s-1)) = 2 := by
  field_simp [show s-1 ≠ 0 by linarith]

theorem exponente : (3.64793562 : ℝ) < 15300551/4194304 ∧
    (15300551 : ℝ)/4194304 < 3.64793564 := by norm_num

end FlujosYSenal
