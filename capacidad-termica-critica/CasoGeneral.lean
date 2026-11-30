import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Algebra del caso general, Lean y Mathlib 4.20.0

En un proyecto Mathlib de esa versión: lake env lean -DwarningAsError=true CasoGeneral.lean
Las identidades de ruido y el cálculo de las dos ramas son algebraicos. Las
afirmaciones sobre LOCC y las estimaciones de probabilidad se prueban en la nota.
-/

namespace CasoGeneral

noncomputable section

/-- Ruido efectivo tras el amplificador, el canal térmico y la pérdida pura final. -/
theorem simulacion (η s δ : ℝ) (hs : 0 < s) :
    s*(η*(1/s-1)+η*(1-δ)) = η*(1-s*δ) := by
  field_simp [ne_of_gt hs]
  ring

structure Punto where
  x : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  hx : 0 ≤ x
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : 0 ≤ w
  total : x+u+v+w=1

structure Cuatro where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

private theorem ultimo (p : Punto) : p.w = 1-p.x-p.u-p.v := by linarith only [p.total]
private theorem resto_nn (p : Punto) : 0 ≤ 1-p.u := by linarith only [p.total,p.hx,p.hv,p.hw]

/-- Cada entrada de la tabla es cuatro veces la probabilidad sin normalizar. -/
def iguales (p q : Punto) : Cuatro :=
  ⟨(1+p.x)*(1+q.x)+p.u*q.u, (1+p.x)*q.u+p.u*(1+q.x),
    p.v*q.v+p.w*q.w, p.v*q.w+p.w*q.v⟩

def distintas (p q : Punto) : Cuatro :=
  ⟨(1+p.x)*q.v+p.u*q.w, (1+p.x)*q.w+p.u*q.v,
    p.v*(1+q.x)+p.w*q.u, p.v*q.u+p.w*(1+q.x)⟩

def exceso (z : Cuatro) (r : ℝ) : ℝ := r - (z.a+z.b+z.c+z.d)/2

/-- Dos veces la probabilidad de la rama por la concurrencia condicional. -/
def dobleCon (z : Cuatro) : ℝ :=
  max 0 (max (max (exceso z z.a) (exceso z z.b)) (max (exceso z z.c) (exceso z z.d)))

def S (p q : Punto) : ℝ := (1-q.u)*p.x+(1-p.u)*q.x
def T (p q : Punto) (s : ℝ) : ℝ := p.x*(1-s)-(1-p.u)*(q.x+q.u+s)
def m (p : Punto) : ℝ := min p.v p.w
def B (p q : Punto) : ℝ := 2*p.x-(q.u+m q)*(1-p.u+p.x)

private theorem s_nn (p q : Punto) : 0 ≤ S p q :=
  add_nonneg (mul_nonneg (resto_nn q) p.hx) (mul_nonneg (resto_nn p) q.hx)

theorem contribucion_igual (p q : Punto) : dobleCon (iguales p q) = S p q := by
  let z := iguales p q
  have ha : exceso z z.a = S p q := by
    dsimp [exceso, z, iguales, S]
    rw [ultimo p, ultimo q]
    ring
  have h2 : 0 ≤ z.b := add_nonneg (mul_nonneg (by linarith only [p.hx]) q.hu)
    (mul_nonneg p.hu (by linarith only [q.hx]))
  have h3 : 0 ≤ z.c := add_nonneg (mul_nonneg p.hv q.hv) (mul_nonneg p.hw q.hw)
  have h4 : 0 ≤ z.d := add_nonneg (mul_nonneg p.hv q.hw) (mul_nonneg p.hw q.hv)
  have hn : 0 ≤ exceso z z.a := ha ▸ s_nn p q
  have hb : exceso z z.b ≤ exceso z z.a := by dsimp [exceso] at *; linarith only [hn,h3,h4]
  have hc : exceso z z.c ≤ exceso z z.a := by dsimp [exceso] at *; linarith only [hn,h2,h4]
  have hd : exceso z z.d ≤ exceso z z.a := by dsimp [exceso] at *; linarith only [hn,h2,h3]
  change max 0 (max (max (exceso z z.a) (exceso z z.b))
    (max (exceso z z.c) (exceso z z.d))) = _
  rw [max_eq_left hb, max_eq_left (max_le hc hd), max_eq_right hn, ha]

private theorem t_minimo (p q : Punto) :
    max (T p q q.w) (T p q q.v) = T p q (m q) := by
  have h : 0 ≤ p.x+(1-p.u) := add_nonneg p.hx (resto_nn p)
  by_cases hvw : q.v ≤ q.w
  · rw [show m q = q.v from min_eq_left hvw, max_eq_right]
    dsimp [T]
    nlinarith only [mul_nonneg h (sub_nonneg.mpr hvw)]
  · have hwv : q.w ≤ q.v := le_of_lt (lt_of_not_ge hvw)
    rw [show m q = q.w from min_eq_right hwv, max_eq_left]
    dsimp [T]
    nlinarith only [mul_nonneg h (sub_nonneg.mpr hwv)]

theorem contribucion_distinta (p q : Punto) :
    dobleCon (distintas p q) = max 0 (max (T p q (m q)) (T q p (m p))) := by
  let z := distintas p q
  have ha : exceso z z.a = T p q q.w := by
    dsimp [z, distintas, exceso, T]; rw [ultimo p, ultimo q]; ring
  have hb : exceso z z.b = T p q q.v := by
    dsimp [z, distintas, exceso, T]; rw [ultimo p, ultimo q]; ring
  have hc : exceso z z.c = T q p p.w := by
    dsimp [z, distintas, exceso, T]; rw [ultimo p, ultimo q]; ring
  have hd : exceso z z.d = T q p p.v := by
    dsimp [z, distintas, exceso, T]; rw [ultimo p, ultimo q]; ring
  change max 0 (max (max (exceso z z.a) (exceso z z.b))
    (max (exceso z z.c) (exceso z z.d))) = _
  rw [ha,hb,hc,hd,t_minimo p q,t_minimo q p]

/-- Identidad exacta que incluye la rama de paridades distintas. -/
theorem dos_ramas (p q : Punto) :
    dobleCon (iguales p q) + dobleCon (distintas p q) =
    max (S p q) (max (B p q) (B q p)) := by
  rw [contribucion_igual, contribucion_distinta]
  have hAdd (a b c : ℝ) : a+max b c = max (a+b) (a+c) := by
    by_cases h : b ≤ c
    · rw [max_eq_right h, max_eq_right (add_le_add_left h a)]
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [max_eq_left h', max_eq_left (add_le_add_left h' a)]
  rw [hAdd, hAdd, add_zero]
  have h1 : S p q + T p q (m q) = B p q := by dsimp [S,T,B]; ring
  have h2 : S p q + T q p (m p) = B q p := by dsimp [S,T,B]; ring
  rw [h1,h2]

theorem techo_concurrencia (p q : Punto) :
    dobleCon (iguales p q) + dobleCon (distintas p q) ≤ 2*max p.x q.x := by
  rw [dos_ramas]
  have hp : p.x ≤ max p.x q.x := le_max_left _ _
  have hq : q.x ≤ max p.x q.x := le_max_right _ _
  have tb (a b : Punto) : B a b ≤ 2*a.x := by
    have h1 : 0 ≤ b.u + m b := add_nonneg b.hu (le_min b.hv b.hw)
    have h2 := mul_nonneg h1 (add_nonneg (resto_nn a) a.hx)
    dsimp [B]
    linarith only [h2]
  apply max_le
  · dsimp [S]
    nlinarith only [hp,hq,mul_nonneg q.hu p.hx,mul_nonneg p.hu q.hx]
  · exact max_le (by linarith only [tb p q,hp]) (by linarith only [tb q p,hq])

/-- Fórmulas de los momentos para un uso, al sustituir a y t en a^j/(2-t^j). -/
theorem momentos (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1/2) :
    (2/(2-δ))^2/(2-(2*(1-δ)/(2-δ))^2) = 1/(1-δ^2/2) ∧
    (2/(2-δ))⁻¹/(2-(2*(1-δ)/(2-δ))⁻¹) = (2-δ)*(1-δ)/(2-3*δ) := by
  have a : 0 < 2-δ := by linarith only [h1]
  have b : 0 < 1-δ := by linarith only [h1]
  have c : 0 < 2-3*δ := by linarith only [h1]
  have d : 0 < 2-δ^2 := by nlinarith only [mul_nonneg h0 (le_of_lt b),h1]
  have e : 2*(2-δ)^2-(2*(1-δ))^2 ≠ 0 := by nlinarith only [d]
  have f : 2*(2*(1-δ))-(2-δ) ≠ 0 := by linarith only [c]
  constructor
  · field_simp [ne_of_gt a, ne_of_gt d, e]
    ring
  · field_simp [ne_of_gt a, ne_of_gt b, ne_of_gt c, f]
    ring

/-- Numerador de la segunda derivada de la divergencia simétrica de la sección 5. -/
theorem numerador_convexidad (t : ℝ) :
    (t+1)^4-16*t^2 = (t-1)^2*(t^2+6*t+1) := by ring

/-- Suma de los excesos normalizados en el mapa de eje fijo de la sección 8. -/
theorem eje_fijo (x u : ℝ) :
    (2*(1-u)*x + 2*(1+x)*u)/(1+(x+u)^2) = 2*(x+u)/(1+(x+u)^2) := by
  congr 1
  ring

/-- Un paso de la recurrencia transforma las razones de probabilidades por cuadrado. -/
theorem razon_cuadrada (z : ℝ) (hz : 0 ≤ z) :
    (1-2*z/(1+z^2))/(1+2*z/(1+z^2)) = ((1-z)/(1+z))^2 := by
  have h1 : 0 < 1+z^2 := by positivity
  have h2 : 0 < 1+z := by linarith only [hz]
  have h3 : 0 < 1+z^2+2*z := by linarith only [h1,hz]
  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
  ring

#print axioms simulacion
#print axioms dos_ramas
#print axioms techo_concurrencia
#print axioms momentos
#print axioms numerador_convexidad
#print axioms eje_fijo
#print axioms razon_cuadrada

end

end CasoGeneral
