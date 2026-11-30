import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Una ronda de paridad aceptada

Lean y Mathlib v4.20.0. En un proyecto con esa dependencia, ejecutar
  lake env lean -DwarningAsError=true CotaCubica.lean

La última desigualdad es P_ig Ψ(p') ≤ Ψ(p₁)+Ψ(p₂), con la tabla de Bell
sustituida explícitamente, incluida la frontera. El texto demuestra las
consecuencias operacionales.
-/

namespace Paridad

/-- Un punto del simplex de coordenadas escaladas; la mayor etiqueta es (1+x)/2. -/
structure Punto where
  x : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  hx : 0 ≤ x
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : 0 ≤ w
  suma : x + u + v + w = 1

def minimo (p : Punto) : ℝ := min p.u (min p.v p.w)
def base (p : Punto) : ℝ := 1 - p.u
noncomputable def potencial (p : Punto) : ℝ := p.x ^ 3 / (minimo p + p.x)
def K (p q : Punto) : ℝ := 1 + (p.x+p.u)*(q.x+q.u)
def S (p q : Punto) : ℝ := base q*p.x + base p*q.x
def M (p q : Punto) : ℝ :=
  min ((1+p.x)*q.u + (1+q.x)*p.u)
    (min (p.v*q.v+p.w*q.w) (p.v*q.w+p.w*q.v))

private theorem minimo_u (p : Punto) : minimo p ≤ p.u := min_le_left _ _
private theorem minimo_v (p : Punto) : minimo p ≤ p.v :=
  (min_le_right _ _).trans (min_le_left _ _)
private theorem minimo_w (p : Punto) : minimo p ≤ p.w :=
  (min_le_right _ _).trans (min_le_right _ _)
private theorem minimo_nn (p : Punto) : 0 ≤ minimo p :=
  le_min p.hu (le_min p.hv p.hw)
private theorem base_nn (p : Punto) : 0 ≤ base p := by
  unfold base
  linarith only [p.suma, p.hx, p.hv, p.hw]

/-- Margen escalar que absorbe los términos cruzados de los dos mínimos. -/
theorem margen (p : Punto) : minimo p ≤ base p - (base p)^3 := by
  unfold base
  have b_nn : 0 ≤ 1 - p.u := base_nn p
  by_cases h : p.u ≤ 1/3
  · have prod : 1 ≤ (1-p.u)*(2-p.u) := by
      have hprod := mul_le_mul
        (show (2/3 : ℝ) ≤ 1-p.u by linarith only [h])
        (show (5/3 : ℝ) ≤ 2-p.u by linarith only [h])
        (by norm_num : (0:ℝ) ≤ 5/3) b_nn
      linarith only [hprod]
    nlinarith only [mul_nonneg p.hu (sub_nonneg.mpr prod), minimo_u p]
  · have prod : 1/2 ≤ p.u*(2-p.u) := by
      nlinarith only [mul_nonneg (show 0 ≤ p.u-1/3 by linarith only [h])
        (show 0 ≤ 5/3-p.u by linarith only [b_nn])]
    have hm : 2*minimo p ≤ 1-p.u := by
      linarith only [minimo_v p, minimo_w p, p.suma, p.hx]
    nlinarith only [mul_nonneg b_nn (sub_nonneg.mpr prod), hm]

private theorem cubo_le_base (p : Punto) : (base p)^3 ≤ base p := by
  linarith only [margen p, minimo_nn p]

/-- Cota para el denominador normalizado de la salida, incluida toda la frontera. -/
theorem presupuesto (p q : Punto) :
    (base q)^3*(minimo p+p.x)+(base p)^3*(minimo q+q.x) ≤ M p q + S p q := by
  let T := (base q)^3*(minimo p+p.x)+(base p)^3*(minimo q+q.x)
  change T ≤ _ + _
  apply (sub_le_iff_le_add).mp
  change T - S p q ≤ min _ (min _ _)
  have slack :
      minimo q*(minimo p+p.x)+minimo p*(minimo q+q.x) ≤
      (base q-(base q)^3)*(minimo p+p.x)+(base p-(base p)^3)*(minimo q+q.x) :=
    add_le_add
      (mul_le_mul_of_nonneg_right (margen q) (add_nonneg (minimo_nn p) p.hx))
      (mul_le_mul_of_nonneg_right (margen p) (add_nonneg (minimo_nn q) q.hx))
  have vp : p.v+p.w = base p-p.x := by unfold base; linarith only [p.suma]
  have vq : q.v+q.w = base q-q.x := by unfold base; linarith only [q.suma]
  have cruz (c : ℝ)
      (hc : 0 ≤ c - (minimo p*(q.v+q.w) + minimo q*(p.v+p.w)) + 2*minimo p*minimo q) :
      T - S p q ≤ c := by
    rw [vp, vq] at hc
    dsimp [T, S]
    nlinarith only [slack, hc]
  apply le_min
  · have bp : (base p)^3 ≤ 1 := by
      calc (base p)^3 ≤ base p := cubo_le_base p
           _ ≤ 1 := by unfold base; linarith only [p.hu]
    have bq : (base q)^3 ≤ 1 := by
      calc (base q)^3 ≤ base q := cubo_le_base q
           _ ≤ 1 := by unfold base; linarith only [q.hu]
    dsimp [T, S]
    nlinarith only [mul_le_mul_of_nonneg_right bp (minimo_nn q),
      mul_le_mul_of_nonneg_right bq (minimo_nn p),
      mul_le_mul_of_nonneg_right (cubo_le_base q) p.hx,
      mul_le_mul_of_nonneg_right (cubo_le_base p) q.hx,
      minimo_u p, minimo_u q, mul_nonneg p.hx q.hu, mul_nonneg q.hx p.hu]
  · apply le_min
    · apply cruz
      nlinarith only [mul_nonneg (sub_nonneg.mpr (minimo_v p)) (sub_nonneg.mpr (minimo_v q)),
        mul_nonneg (sub_nonneg.mpr (minimo_w p)) (sub_nonneg.mpr (minimo_w q))]
    · apply cruz
      nlinarith only [mul_nonneg (sub_nonneg.mpr (minimo_v p)) (sub_nonneg.mpr (minimo_w q)),
        mul_nonneg (sub_nonneg.mpr (minimo_w p)) (sub_nonneg.mpr (minimo_v q))]

private theorem suma_cubos (i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (i^2+j^2)^3 ≤ 2*(i^3+j^3)^2 := by
  have h : 0 ≤ i^4 + 2*i^3*j + 2*i*j^3 + j^4 := by positivity
  nlinarith only [mul_nonneg (sq_nonneg (i-j)) h]

private theorem cauchy (i j U V : ℝ) (hU : 0 < U) (hV : 0 < V) :
    (i^3+j^3)^2 ≤ (i^6/U+j^6/V)*(U+V) := by
  have h : (i^3+j^3)^2 * (U*V) ≤ (i^6*V+j^6*U)*(U+V) := by
    nlinarith only [sq_nonneg (i^3*V-j^3*U)]
  calc (i^3+j^3)^2 ≤ ((i^6*V+j^6*U)*(U+V))/(U*V) := (le_div_iff₀ (mul_pos hU hV)).2 h
       _ = _ := by field_simp [ne_of_gt hU, ne_of_gt hV]

private theorem holder (a b U V : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hU : 0 < U) (hV : 0 < V) :
    (a+b)^3 ≤ 2*(a^3/U+b^3/V)*(U+V) := by
  let i := Real.sqrt a
  let j := Real.sqrt b
  have hia : i^2 = a := Real.sq_sqrt ha
  have hjb : j^2 = b := Real.sq_sqrt hb
  have hia6 : i^6 = a^3 := by rw [← hia]; ring
  have hjb6 : j^6 = b^3 := by rw [← hjb]; ring
  have h1 := suma_cubos i j (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rw [hia, hjb] at h1
  have h2 := cauchy i j U V hU hV
  rw [hia6, hjb6] at h2
  linarith only [h1, h2]

/-- En el interior se cancelan los denominadores del lema de Hölder. -/
private theorem cubica_interior (p q : Punto) (hp : 0 < p.x) (hq : 0 < q.x) :
    (S p q)^3 ≤ 2*(potencial p + potencial q)*(M p q + S p q) := by
  have bp : 0 < base p := by unfold base; linarith only [p.suma, hp, p.hv, p.hw]
  have bq : 0 < base q := by unfold base; linarith only [q.suma, hq, q.hv, q.hw]
  have mp : 0 < minimo p+p.x := add_pos_of_nonneg_of_pos (minimo_nn p) hp
  have mq : 0 < minimo q+q.x := add_pos_of_nonneg_of_pos (minimo_nn q) hq
  let U := (base q)^3*(minimo p+p.x)
  let V := (base p)^3*(minimo q+q.x)
  have hu : 0 < U := mul_pos (pow_pos bq 3) mp
  have hv : 0 < V := mul_pos (pow_pos bp 3) mq
  have calc_p : (base q * p.x)^3 / U = potencial p := by
    dsimp [U, potencial]
    rw [mul_pow]
    field_simp [ne_of_gt bq, ne_of_gt mp]
    ring
  have calc_q : (base p * q.x)^3 / V = potencial q := by
    dsimp [V, potencial]
    rw [mul_pow]
    field_simp [ne_of_gt bp, ne_of_gt mq]
    ring
  have hh := holder (base q*p.x) (base p*q.x) U V
    (mul_nonneg bq.le hp.le) (mul_nonneg bp.le hq.le) hu hv
  rw [calc_p, calc_q] at hh
  change (S p q)^3 ≤ 2*(potencial p + potencial q)*(U+V) at hh
  have hbudget : U+V ≤ M p q + S p q := presupuesto p q
  have hpot : 0 ≤ potencial p + potencial q :=
    add_nonneg (div_nonneg (pow_nonneg hp.le _) mp.le) (div_nonneg (pow_nonneg hq.le _) mq.le)
  exact hh.trans (mul_le_mul_of_nonneg_left hbudget (by linarith only [hpot]))

private theorem potencial_nn (p : Punto) : 0 ≤ potencial p :=
  div_nonneg (pow_nonneg p.hx _) (add_nonneg (minimo_nn p) p.hx)

private theorem suma_nn (p q : Punto) : 0 ≤ S p q :=
  add_nonneg (mul_nonneg (base_nn q) p.hx) (mul_nonneg (base_nn p) q.hx)

private theorem minimo_salida_nn (p q : Punto) : 0 ≤ M p q := by
  have pa : 0 ≤ 1+p.x := by linarith only [p.hx]
  have qa : 0 ≤ 1+q.x := by linarith only [q.hx]
  exact le_min (add_nonneg (mul_nonneg pa q.hu) (mul_nonneg qa p.hu))
    (le_min (add_nonneg (mul_nonneg p.hv q.hv) (mul_nonneg p.hw q.hw))
      (add_nonneg (mul_nonneg p.hv q.hw) (mul_nonneg p.hw q.hv)))

private theorem cubica_frontera (p q : Punto) (hp : p.x = 0) :
    (S p q)^3 ≤ 2*(potencial p + potencial q)*(M p q + S p q) := by
  have hpp : potencial p = 0 := by simp [potencial, hp]
  have hs : S p q = base p*q.x := by simp [S, hp]
  by_cases hq : q.x = 0
  · simp [hs, hq, hp, potencial]
  have mq : 0 < minimo q+q.x := add_pos_of_nonneg_of_pos (minimo_nn q) (lt_of_le_of_ne q.hx (Ne.symm hq))
  have cancel : potencial q * (minimo q + q.x) = q.x^3 := div_mul_cancel₀ _ (ne_of_gt mq)
  have bp : (base p)^3*(minimo q+q.x) ≤ M p q + S p q := by
    have first := mul_nonneg (pow_nonneg (base_nn q) 3) (add_nonneg (minimo_nn p) p.hx)
    linarith only [presupuesto p q, first]
  have h1 := mul_le_mul_of_nonneg_left bp (potencial_nn q)
  have h2 := mul_nonneg (potencial_nn q) (add_nonneg (minimo_salida_nn p q) (suma_nn p q))
  calc (S p q)^3 = (base p)^3*q.x^3 := by rw [hs, mul_pow]
       _ = potencial q*((base p)^3*(minimo q+q.x)) := by rw [← cancel]; ring
       _ ≤ potencial q*(M p q+S p q) := h1
       _ ≤ _ := by rw [hpp]; linarith only [h2]

private theorem simetria (p q : Punto) : S q p = S p q ∧ M q p = M p q := by
  constructor
  · dsimp [S]; ring
  · dsimp [M]
    congr 1
    · ring
    · congr 1 <;> ring

/-- P_ig Ψ(p') ≤ Ψ(p₁)+Ψ(p₂) para todo el simplex, con 0/0 = 0. -/
theorem una_ronda (p q : Punto) :
    K p q/2 * ((S p q/K p q)^3 / (M p q/K p q + S p q/K p q)) ≤
    potencial p + potencial q := by
  have hpot := add_nonneg (potencial_nn p) (potencial_nn q)
  by_cases hs : S p q = 0
  · simpa [hs] using hpot
  have hden := add_pos_of_nonneg_of_pos (minimo_salida_nn p q) (lt_of_le_of_ne (suma_nn p q) (Ne.symm hs))
  have hk1 : 1 ≤ K p q := by
    unfold K
    linarith only [mul_nonneg (add_nonneg p.hx p.hu) (add_nonneg q.hx q.hu)]
  have hk : 0 < K p q := by linarith only [hk1]
  have hmain : (S p q)^3 ≤ 2*(potencial p + potencial q)*(M p q + S p q) := by
    rcases p.hx.eq_or_lt with h | hp
    · exact cubica_frontera p q h.symm
    rcases q.hx.eq_or_lt with h | hq
    · have hrev := cubica_frontera q p h.symm
      rw [(simetria p q).1, (simetria p q).2, add_comm (potencial q) (potencial p)] at hrev
      exact hrev
    exact cubica_interior p q hp hq
  have hmore := mul_le_mul_of_nonneg_right hk1
    (mul_nonneg hpot hden.le)
  have hdiv : (S p q)^3 / (2*K p q*(M p q + S p q)) ≤ potencial p + potencial q := by
    apply (div_le_iff₀ (by positivity : 0 < 2*K p q*(M p q + S p q))).2
    nlinarith only [hmain, hmore]
  calc K p q/2 * ((S p q/K p q)^3 / (M p q/K p q + S p q/K p q)) =
       (S p q)^3 / (2*K p q*(M p q + S p q)) := by
         rw [← add_div]
         field_simp [ne_of_gt hk, ne_of_gt hden]
         ring
       _ ≤ _ := hdiv

/-- Si la pureza de un par de Bell diagonal supera 1/2, entonces x² > 3m². -/
theorem umbral_pureza (p : Punto) (h : p.u*p.v+p.v*p.w+p.w*p.u < p.x^2) :
    3*(minimo p)^2 < p.x^2 := by
  have uv := mul_le_mul (minimo_u p) (minimo_v p) (minimo_nn p) p.hu
  have vw := mul_le_mul (minimo_v p) (minimo_w p) (minimo_nn p) p.hv
  have wu := mul_le_mul (minimo_w p) (minimo_u p) (minimo_nn p) p.hw
  nlinarith only [uv, vw, wu, h]

/-- Amplificación transversal exacta en la raíz relevante del punto fijo. -/
theorem amplificacion (r : ℝ) (h : r^4+4*r=1) (hr : r < 1) :
    2*(1-r)/(1+r^2) = Real.sqrt 2 := by
  have den : 0 < 1+r^2 := by positivity
  have hcuad : (1+r^2)^2 = 2*(1-r)^2 := by nlinarith only [h]
  apply (div_eq_iff (ne_of_gt den)).2
  apply (sq_eq_sq₀ (by linarith only [hr]) (mul_nonneg (Real.sqrt_nonneg 2) den.le)).1
  calc (2*(1-r))^2 = 2*(1+r^2)^2 := by nlinarith only [hcuad]
       _ = (Real.sqrt 2 * (1+r^2))^2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

#print axioms una_ronda
#print axioms umbral_pureza
#print axioms amplificacion

end Paridad
