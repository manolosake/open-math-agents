import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
Identidades finitas de la nota. La reducción física, la estructura de los
estabilizadores, la estimación de las colas y la integración se prueban en LaTeX.
-/
namespace DecodificacionColectiva

theorem exceso_proyeccion (D f : ℝ) (hD : 1 < D) :
    let s := (1-f)/(D^2-1)
    2*(f+(D/2-1)*s)-(f+(2*D-1)*s) = (D*f-1)/(D-1) := by
  dsimp only
  have hsq : 0 < D^2-1 := by nlinarith [sq_nonneg (D-1)]
  have hd : D-1 ≠ 0 := by linarith
  field_simp [ne_of_gt hsq, hd]
  ring

/-- Un índice activo que aumenta el rango puede dejar masa cero o doble al retirarse. -/
theorem variacion_columna (v u : ℝ) (hv : 0 ≤ v) (hu : u = 0 ∨ u = v ∨ u = 2*v) :
    |v-u| ≤ v := by
  apply abs_le.mpr
  rcases hu with h | h | h <;> subst u <;> constructor <;> linarith

/-- Cociente de verosimilitudes para pasar y fallar el test en una rama. -/
theorem odds_de_una_rama (exito fallo exito₀ fallo₀ u l : ℝ)
    (href : exito₀ ≤ fallo₀) (hlo : l*fallo₀ ≤ fallo)
    (hhi : exito ≤ u*exito₀) (hl : 0 < l) (hu : 0 ≤ u) :
    l*exito ≤ u*fallo := by
  calc
    l*exito ≤ l*(u*exito₀) := mul_le_mul_of_nonneg_left hhi hl.le
    _ ≤ l*(u*fallo₀) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left href hu) hl.le
    _ = u*(l*fallo₀) := by ring
    _ ≤ u*fallo := mul_le_mul_of_nonneg_left hlo hu

/-- Error de un bit lógico ante una corrección X aleatoria independiente. -/
theorem fidelidad_corregida (x q : ℝ) :
    (1-q)*((1+x)/2)+q*((1-x)/6) =
      (1+x)/2-((1+2*x)/3)*q := by ring

/-- Constante de sensibilidad de la activación en el intervalo de la nota. -/
theorem tasa_activacion (x : ℝ) (hx : 0 ≤ x) (hmax : x ≤ 1/10) :
    1/(1-x)+1/(2+x) ≤ 5/3 := by
  have ha : 0 < 1-x := by linarith
  have hb : 0 < 2+x := by linarith
  have hl : 1/(1-x) ≤ 10/9 := (div_le_iff₀ ha).2 (by linarith)
  have hr : 1/(2+x) ≤ 1/2 := (div_le_iff₀ hb).2 (by linarith)
  linarith

#print axioms exceso_proyeccion
#print axioms variacion_columna
#print axioms odds_de_una_rama
#print axioms fidelidad_corregida
#print axioms tasa_activacion
theorem ventaja_marcas (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
    let q := (1-x)/(2+x)
    (1-2*q)/q = 3*x/(1-x) := by
  dsimp only
  have ha : 2+x ≠ 0 := by linarith
  have hb : 1-x ≠ 0 := by linarith
  field_simp [ha, hb]
  ring

theorem division_binaria (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a/(a+b))*(1/(2*a)) + (b/(a+b))*(1/(2*b)) = 1/(a+b) := by
  have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp [ne_of_gt ha, ne_of_gt hb, hab]
  ring

#print axioms ventaja_marcas
#print axioms division_binaria

theorem seleccion_de_registros (p f g s t c : ℝ) (hg : g < 1)
    (hmedia : p*f ≤ p*g+(1-g)*(s+t)) (hc : t ≤ c) :
    p*(f-g)/(1-g) - c ≤ s := by
  have hpos : 0 < 1-g := by linarith
  have h := (div_le_iff₀ hpos).2 (show p*(f-g) ≤ (s+t)*(1-g) by nlinarith)
  linarith

#print axioms seleccion_de_registros
end DecodificacionColectiva

