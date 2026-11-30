import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Cálculos escalares para «Cuándo puede un bloque térmico preparar un par con un error pequeño»

Mathlib 4.20.0. Ejecutar desde el proyecto con esa dependencia:
lake env lean -DwarningAsError=true BloquesTermicos.lean

El cálculo de operaciones locales y los límites uniformes se demuestran en el PDF.
-/

namespace BloquesTermicos

/-- Ruido de los dos canales de ganancia unidad obtenidos por composición. -/
theorem composiciones (h g δ : ℝ) (hh : 0 < h) (hg : 0 < g) :
    h*(1/h-1)+h*(1-δ) = 1-h*δ ∧ (g-δ)/g = 1-δ/g := by
  constructor
  · field_simp [ne_of_gt hh]
    ring
  · field_simp [ne_of_gt hg]

/-- Ecuación de la varianza EPR, sin los denominadores positivos del modelo. -/
theorem simulador (q t δ : ℝ)
    (ht : t*(2-(1+q)*δ) = 2*q-(1+q)*δ) :
    (1+t)*(1-q) = (1-δ)*(1-t)*(1+q) := by
  nlinarith only [ht]

theorem diferencia_temperaturas (q t δ : ℝ)
    (ht : t*(2-(1+q)*δ) = 2*q-(1+q)*δ) :
    (q-t)*(2-(1+q)*δ) = (1-q^2)*δ := by
  nlinarith only [ht]

/-- La mayor varianza clásica en t es la menor en u. -/
theorem enlace_varianzas (q t u : ℝ)
    (hu : u*(1+q^2+2*q*t) = t*(1+q^2)+2*q) :
    (u-q)*(1-t)*(1-q) = (t+q)*(1-u)*(1+q) := by
  nlinarith only [hu]

theorem exponente_momento (s : ℝ) : s^2-(s+1)*(s-1)=1 := by ring

/-- Completar el cuadrado da el exponente óptimo en s para γ fijo. -/
theorem exponente_bloque (γ s : ℝ) :
    4*γ*(s*(1-γ*(s+1))) = (1-γ)^2-(2*γ*s-(1-γ))^2 := by ring

theorem ejemplo_sexto :
    (5/2 : ℝ)*(1-(1/6)*(5/2+1)) = 25/24 := by norm_num

/-- Para peso w = n+2, el factor geométrico del código de una base es ≤ 4/3. -/
theorem factor_paridad (n : ℕ) :
    ((n : ℝ)+2)*(2/3 : ℝ)^(n+1) ≤ 4/3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : 0 ≤ (2/3 : ℝ)^(n+1) := by positivity
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hprod := mul_nonneg hn hp
    rw [Nat.cast_succ, pow_succ (2/3 : ℝ) (n+1)]
    nlinarith only [ih, hprod]

theorem cuarta_diferencia (a b c d : ℝ) :
    let f := fun j : ℝ => a*j^3+b*j^2+c*j+d
    f 4-4*f 3+6*f 2-4*f 1+f 0=0 := by
  dsimp
  ring

theorem cociente_optico (h j z : ℝ) (hh : 0 < h) (hz : 0 < z) :
    (2*(j-h)/z)/(h/z) = 2*(j/h-1) := by
  field_simp [ne_of_gt hh, ne_of_gt hz]

#print axioms composiciones
#print axioms simulador
#print axioms diferencia_temperaturas
#print axioms enlace_varianzas
#print axioms exponente_momento
#print axioms exponente_bloque
#print axioms ejemplo_sexto
#print axioms factor_paridad
#print axioms cuarta_diferencia
#print axioms cociente_optico

end BloquesTermicos
