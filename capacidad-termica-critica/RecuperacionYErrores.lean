import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identidades escalares en la ley de producto, el código de repetición
y la división de un síndrome. Las cotas de operadores se prueban en la nota. -/
namespace RecuperacionYErrores

theorem factor_dos (a b c d : ℝ) (hn : a+b+c+d=1) (h : c+d≠0) :
    1+(2*a-1)/(c+d)=(a-b)/(c+d) := by
  field_simp
  linarith

theorem exceso_repeticion (u v l t : ℝ) :
    2*(u+v)-((u+v)+(u-v)+(l+t)+(l-t))=2*(v-l) := by ring

theorem cociente_repeticion (v l : ℝ) (hl : l≠0) :
    1+2*(v-l)/(2*l)=v/l := by
  field_simp
  ring

theorem factor_isotropico (x : ℝ) (h : 1-x≠0) :
    1+x/((1-x)/3)=(1+2*x)/(1-x) := by
  field_simp
  ring

theorem probabilidad_par (u v : ℝ) :
    ((1+u)/2)*((1+v)/2)+((1-u)/2)*((1-v)/2)=(1+u*v)/2 := by ring

theorem probabilidad_impar (u v : ℝ) :
    ((1-u)/2)*((1+v)/2)+((1+u)/2)*((1-v)/2)=(1-u*v)/2 := by ring

end RecuperacionYErrores

#print axioms RecuperacionYErrores.factor_dos
#print axioms RecuperacionYErrores.exceso_repeticion
#print axioms RecuperacionYErrores.cociente_repeticion
#print axioms RecuperacionYErrores.factor_isotropico
#print axioms RecuperacionYErrores.probabilidad_par
#print axioms RecuperacionYErrores.probabilidad_impar
