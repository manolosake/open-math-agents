import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ExtraccionDosRegistros

theorem polinomio_contraste (a b : ℝ) :
    (a^2-b^2)^2-4*b^2*(a+b)^2 = (a+b)^2*((a-b)^2-4*b^2) := by
  ring

theorem contraste_entrada (x : ℝ) :
    (((1+x)/2)^2-((1-x)/6)^2)^2 -
      4*((1-x)/6)^2*(((1+x)/2)+((1-x)/6))^2 =
      x*(2+x)^3/27 := by
  ring

theorem exito_entrada (x : ℝ) :
    (((1+x)/2)^2-((1-x)/6)^2)^2 +
      8*((1-x)/6)^2*(((1+x)/2)+((1-x)/6))^2 =
      (2+x)^2*(1+2*x^2)/27 := by
  ring

theorem multiplicacion_exceso (x : ℝ) :
    (2+x)^2*(2*x+x^2) = x*(2+x)^3 := by
  ring

theorem comparacion_filtro (z q α γ d : ℝ)
    (h : z ≤ q) (ha : 0 ≤ α) (hg : 0 ≤ γ) (hd : 0 ≤ d) :
    (2*γ*z-2*α*q*d)*(γ+2*d*α) ≤
      (4*α*q*d+2*γ*z)*(γ-d*α) := by
  apply sub_nonneg.mp
  calc
    _ = 6*α*γ*d*(q-z) := by ring
    _ ≥ 0 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hg) hd)
        (sub_nonneg.mpr h)

theorem pesos_de_salto (x : ℝ) :
    (1-x)/6+(((1+x)/2)-((1-x)/6))/2 = (2+x)/6 ∧
    (1-x)/6-(((1+x)/2)-((1-x)/6))/2 = -x/2 := by
  constructor <;> ring

theorem cota_probabilidad_signo (x : ℝ) : 2*((1-x)/6) = (1-x)/3 := by
  ring

theorem cota_sustituciones (x m b : ℝ) (hx : x < 1)
    (h : ((1-x)/3)*m ≤ b) : m ≤ 3*b/(1-x) := by
  have hh : (1-x)*m ≤ 3*b := by
    calc
      (1-x)*m = 3*(((1-x)/3)*m) := by ring
      _ ≤ 3*b := mul_le_mul_of_nonneg_left h (by norm_num)
  exact (le_div_iff₀ (sub_pos.mpr hx)).mpr (by simpa [mul_comm] using hh)

end ExtraccionDosRegistros
