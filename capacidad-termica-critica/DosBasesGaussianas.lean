import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Identidades escalares. La construcción física y las estimaciones en norma están en el PDF. -/
namespace DosBasesGaussianas

/-- La retroalimentación elimina el cociente local incluso si se atraviesa el borde. -/
theorem plegado (a j k m q theta : ℝ) (hm : m ≠ 0) (hf : a+j=k+m*q) :
    q*theta+k*theta/m-a*theta/m = j*theta/m := by
  field_simp [hm]
  have h := congrArg (fun z : ℝ => z * theta) hf
  dsimp at h
  nlinarith

/-- La eliminación de la fase de los dos centros es local. -/
theorem fase_centrada (x y r s : ℝ) :
    (x+r)*(y+s)-s*x-r*y-r*s=x*y := by ring

/-- El exceso no normalizado del primer bloque de Fock es exactamente lineal en el numerador. -/
theorem par_fock (N T d : ℝ) (hT : T ≠ 0) (hN : N*(N+1)=2-d) :
    2 * ((1/T) - (N*(N+1)-1)/T) / T = 2*d/T^2 := by
  rw [hN]
  field_simp [hT]
  ring

/-- La varianza extraída del grafo gaussiano da el margen de simulación en cualquier anchura. -/
theorem margen_general (b V d : ℝ) (hV : V^2=(b+1/2)^2-b*d)
    (hD : b+1/2+V ≠ 0) :
    2*b+1-2*V = 2*b*d / (b+1/2+V) := by
  apply (eq_div_iff hD).mpr
  nlinarith

/-- Diferencia de los dos determinantes que controla el criterio de los rectángulos. -/
theorem criterio_rectangulo (a b s : ℝ) :
    s^2*(a+b)^2/16 -
      ((1-a^2)*(1-b^2)/16+s^2*(a-b)^2/16) =
      (4*a*b*s^2-(1-a^2)*(1-b^2))/16 := by ring

/-- Probabilidad del sector y pendiente del exceso condicionado a la proyección. -/
theorem borde_fock :
    (1+(2:ℝ)/3+(2:ℝ)/9)/3=17/27 ∧
      ((2:ℝ)/9)/(17/27)=6/17 ∧ ((1:ℝ)/4)*(2/9)=1/18 := by norm_num

/-- Normalización de la distribución de Bell en el borde óptico. -/
theorem masas_bell : (1/2:ℝ)+5/34+3/17+3/17=1 := by norm_num

end DosBasesGaussianas
