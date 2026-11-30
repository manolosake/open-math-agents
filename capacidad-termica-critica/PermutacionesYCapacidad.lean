import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sólo las identidades escalares del manuscrito. Los aspectos gaussianos,
de Schur y de destilación se demuestran en la nota matemática. -/
namespace PermutacionesYCapacidad

theorem preparacion (N δ : ℝ) (h : N + 1 - δ ≠ 0) :
    N/(N+1-δ) * N*(N+1) - N^2 = N^2*δ/(N+1-δ) := by
  field_simp
  ring

theorem determinante_nucleo (N u C : ℝ) (hc : C^2 = N^2+u) :
    (N-u)^2-C^2 = -u*(1+2*N-u) := by
  rw [hc]
  ring

theorem exceso_filtro (H J T : ℝ) (h : T ≠ 0) :
    2 * ((1+H^2+J^2+2*J)/(2*T)) - (1+2*H+H^2+J^2)/T
        = 2*(J-H)/T := by
  field_simp
  ring

theorem racionalizacion (u C : ℝ) (h : C+1 ≠ 0) (hc : C^2=1+u) :
    C-1+u = u*(1 + 1/(C+1)) := by
  field_simp
  nlinarith

theorem pureza_intercambio (N u : ℝ) :
    (1+2*N-2*u)^2 - (2*u-2*N)^2 = 1+4*N-4*u := by ring

theorem polinomio_tres (y : ℝ) :
    -5032*(1+y)^6 + 21647*y*(1+y)^5 - 36064*y^2*(1+y)^4 +
      30836*y^3*(1+y)^3 - 14241*y^4*(1+y)^2 + 3132*y^5*(1+y) - 180*y^6
    = -5032-8545*y-3309*y^2+2410*y^3+2873*y^4+945*y^5+98*y^6 := by ring

theorem fidelidad_en_cero : (299/2660:ℚ)/(365/1064) = 598/1825 := by norm_num

end PermutacionesYCapacidad

#print axioms PermutacionesYCapacidad.preparacion
#print axioms PermutacionesYCapacidad.determinante_nucleo
#print axioms PermutacionesYCapacidad.exceso_filtro
#print axioms PermutacionesYCapacidad.racionalizacion
#print axioms PermutacionesYCapacidad.pureza_intercambio
#print axioms PermutacionesYCapacidad.polinomio_tres
#print axioms PermutacionesYCapacidad.fidelidad_en_cero
