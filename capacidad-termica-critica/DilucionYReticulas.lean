import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Identidades escalares usadas en el cuaderno. Las hipótesis sobre las
medidas de retícula, instrumentos LOCC y probabilidades están en el PDF. -/
namespace DilucionYReticulas

theorem inversion_momentos (a b p q h : ℝ) :
    b * (b*p - a*q - (b-a)*h) + a * (b*q - a*p - (b-a)*h)
      = (b^2-a^2)*(p-h) := by ring

theorem paridad_positiva (y h : ℝ) :
    (1+y-h) - (1-h)*(1+y) = h*y := by ring

theorem filtro_extremo (u v : ℝ) :
    2*(5/12)*(1/12)*(u^2+v^2)-2*(1/3)^2*u*v+4*u*v*(1/12)*(1/4)
      = (5/72)*(u-v)^2 := by ring

theorem reflexion (d p q : ℝ) (hd : d + 1 ≠ 0) :
    d*((d*p+q)/(d+1)) - ((p+d*q)/(d+1)) = (d-1)*p := by
  field_simp
  ring

theorem umbral_noventa : ((13 + 1/2)/(13+2) : ℚ) = 9/10 := by norm_num

theorem traza_plana (a b c : ℝ) :
    (a+c, b+(-b), c+a) = (a+c, 0, a+c) := by
  simp [add_comm]

theorem paridad_memoria (a b x : ℝ) :
    2*((1+x)/2*a + (1-x)/6*b)
      - (((1+x)/2+(1-x)/6)*(a+b) + 2*((1-x)/6)*(1-a-b))
      = (2*a-1+x*(1+a-3*b))/3 := by ring

theorem punto_fijo (m x : ℝ) :
    m*(3+(1+2*x)*m)-((2+x)*m+3*x) = (1+m)*((1+2*x)*m-3*x) := by ring

theorem contraccion (x m : ℝ) :
    3*(1+x)*((1+2*x)*((2+x)*m+3*x)-3*x*(3+(1+2*x)*m))*(m+1)
     = 2*(1-x)*((1+2*x)*m-3*x)*(((2+x)*m+3*x)+(3+(1+2*x)*m)) := by ring

theorem sonda_anisotropa (v b q w X U : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w)
    (h1 : v ≤ (v+2*b)*U) (h2 : X ≤ U) :
    v*q+w*X ≤ ((v+2*b)*q+w)*U := by
  have a := mul_le_mul_of_nonneg_right h1 hq
  have c := mul_le_mul_of_nonneg_left h2 hw
  nlinarith

end DilucionYReticulas

#print axioms DilucionYReticulas.inversion_momentos
#print axioms DilucionYReticulas.paridad_positiva
#print axioms DilucionYReticulas.filtro_extremo
#print axioms DilucionYReticulas.reflexion
#print axioms DilucionYReticulas.umbral_noventa
#print axioms DilucionYReticulas.traza_plana
#print axioms DilucionYReticulas.paridad_memoria
#print axioms DilucionYReticulas.punto_fijo
#print axioms DilucionYReticulas.contraccion
#print axioms DilucionYReticulas.sonda_anisotropa
