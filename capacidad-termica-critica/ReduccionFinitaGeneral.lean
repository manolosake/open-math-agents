import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Reducción finita cerca del umbral óptico

Lean y Mathlib 4.20.0. Se formalizan la preparación por pérdida, el margen
efectivo, la factorización de la matriz gaussiana, la identidad del testigo,
la cota de Fisher y el paso de una malla diádica a todo margen pequeño.
Las hipótesis operacionales de la malla y la continuidad de la destilación
se demuestran en el PDF, no se formalizan aquí.

Ejecución desde un proyecto con Mathlib de esa versión:
  lake env lean -DwarningAsError=true ReduccionFinitaGeneral.lean
-/

namespace ReduccionFinitaGeneral

noncomputable section

theorem covarianza_fisica (M s : ℝ) :
    (M*(1-s)-s/2)*(M*(1-s)-s/2+1)-(M*(1-s))^2
      = (1-s)^2*(M+1/4)-1/4 := by ring

theorem preparacion_por_perdida (N C : ℝ) (hN : N ≠ 0) (hN1 : N+1 ≠ 0)
    (hC : C ≠ 0) :
    C^2/(N*(N+1))*(N+1-(N+1)*(1-(N/C)^2)) = N := by
  field_simp [hN, hN1, hC]
  ring

theorem margen_efectivo (C s : ℝ) (hC : C ≠ 0) :
    (C-s/2+1)*(1-((C-s/2)/C)^2) =
      s+s*(1-3*s/4)/C-s^2*(1-s/2)/(4*C^2) := by
  field_simp [hC]
  ring

theorem intervalo_del_margen (M s : ℝ) (hM : 1 ≤ M) (hs : 0 ≤ s) (hs1 : s ≤ 1/8) :
    let C := M*(1-s)
    let γ := (C-s/2+1)*(1-((C-s/2)/C)^2)
    s ≤ γ ∧ γ ≤ s+2*s/M := by
  let C := M*(1-s)
  let B := 1-3*s/4-s*(1-s/2)/(4*C)
  change s ≤ (C-s/2+1)*(1-((C-s/2)/C)^2) ∧
    (C-s/2+1)*(1-((C-s/2)/C)^2) ≤ s+2*s/M
  have hMp : 0 < M := by linarith
  have hCM : 7/8*M ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg hMp.le (show (0:ℝ) ≤ 1-s-7/8 by linarith)]
  have hC7 : (7/8:ℝ) ≤ C := by linarith only [hCM,hM]
  have hCp : 0 < C := by linarith
  have h4C : 0 < 4*C := by linarith
  have hterm : s*(1-s/2)/(4*C) ≤ 1/4 := by
    apply (div_le_iff₀ h4C).2
    nlinarith only [sq_nonneg s,hC7,hs1]
  have ht0 : 0 ≤ s*(1-s/2)/(4*C) :=
    div_nonneg (mul_nonneg hs (by linarith)) h4C.le
  have hB0 : 0 ≤ B := by dsimp [B]; linarith only [hterm,hs1]
  have hB1 : B ≤ 1 := by dsimp [B]; linarith only [ht0,hs]
  have hcs : 0 ≤ s/C := div_nonneg hs hCp.le
  have hcs2 : s/C ≤ 2*s/M := by
    apply (div_le_div_iff₀ hCp hMp).2
    nlinarith only [mul_nonneg hs (show 0 ≤ 2*C-M by linarith only [hCM,hM])]
  have hγ : (C-s/2+1)*(1-((C-s/2)/C)^2) = s+(s/C)*B := by
    rw [margen_efectivo C s (ne_of_gt hCp)]
    dsimp [B]
    field_simp [ne_of_gt hCp]
    ring
  rw [hγ]
  constructor
  · linarith only [mul_nonneg hcs hB0]
  · linarith only [mul_le_mul_of_nonneg_left hB1 hcs,hcs2]


theorem factores_del_nucleo (C s : ℝ) :
    (C-s/2+1)^2-C^2 = (1-s/2)*(2*C+1-s/2) := by ring

theorem senal_del_testigo (s a : ℝ) (ha : a ≠ 0) (hs : 1-s/2 ≠ 0) :
    2*(1/(1-s/2)-1)/((1-s/2)*a) = s/((1-s/2)^2*a) := by
  let b : ℝ := 1-s/2
  have hb : b ≠ 0 := hs
  change 2*(1/b-1)/(b*a) = s/(b^2*a)
  have hs' : s = 2*(1-b) := by dsimp [b]; ring
  rw [hs']
  field_simp [ha, hb]
  ring_nf
  simp

theorem cota_de_la_senal (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1/8) :
    s/3 ≤ s/((1-s/2)^2*(3-5*s/2)) := by
  have hB : 0 < 3-5*s/2 := by linarith
  have hF : 0 < 1-s/2 := by linarith
  have hF2 : (1-s/2)^2 ≤ 1 := by
    nlinarith only [mul_nonneg hs (show 0 ≤ 4-s by linarith)]
  have hD : 0 < (1-s/2)^2*(3-5*s/2) := mul_pos (pow_pos hF _) hB
  have hD3 : (1-s/2)^2*(3-5*s/2) ≤ 3 := by
    linarith only [mul_le_mul_of_nonneg_right hF2 hB.le, hs]
  apply (le_div_iff₀ hD).2
  nlinarith only [mul_nonneg hs (sub_nonneg.mpr hD3)]


theorem fisher_acotada (M s : ℝ) (hM : 1 ≤ M) (hs : s ≤ 1/8) :
    2*(M+1/4)/((M+1/4)*(1-s)^2-1/4) ≤ 4 := by
  have hA : 0 ≤ M+1/4 := by linarith
  have hbas : (49/64 : ℝ) ≤ (1-s)^2 := by
    nlinarith only [mul_nonneg
      (show (0:ℝ) ≤ 1-s-7/8 by linarith)
      (show (0:ℝ) ≤ 1-s+7/8 by linarith)]
  have hp := mul_nonneg hA (sub_nonneg.mpr hbas)
  have hden : 0 < (M+1/4)*(1-s)^2-1/4 := by nlinarith only [hp,hM]
  apply (div_le_iff₀ hden).2
  nlinarith only [hp,hM]

/-- Una cota en márgenes 3*a*2^(-n), con a la primera escala disponible,
implica la cota en cada margen positivo menor o igual que 3*a. -/
theorem de_la_malla_al_continuo (Q : ℝ → ℝ) (a c : ℝ) (ha : 0 < a)
    (hc : 0 ≤ c) (hmono : Monotone Q)
    (hmalla : ∀ n : ℕ, c*(a*((1:ℝ)/2)^n)^2 ≤ Q (3*(a*((1:ℝ)/2)^n)))
    (δ : ℝ) (hδ : 0 < δ) (hδa : δ ≤ 3*a) :
    (c/36)*δ^2 ≤ Q δ := by
  let r : ℝ := 1/2
  have hden : 0 < 3*a := by linarith
  have hx : δ/(3*a) ≤ 1 := (div_le_one hden).2 hδa
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hδ hden) hx (show 0 < r by norm_num [r]) (show r < 1 by norm_num [r])
  have h1 := (lt_div_iff₀ hden).1 hlo
  have h2 := (div_le_iff₀ hden).1 hhi
  let w := a*r^(n+1)
  have hw3 : 3*w ≤ δ := by dsimp [w]; linarith only [h1]
  have hw6 : δ ≤ 6*w := by
    dsimp [w]
    rw [pow_succ]
    dsimp [r] at h2 ⊢
    linarith only [h2]
  have hsums : 0 ≤ 6*w+δ := by linarith only [hδ,hw6]
  have hsq : δ^2 ≤ (6*w)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw6) hsums]
  calc
    (c/36)*δ^2 ≤ c*w^2 := by
      nlinarith only [mul_nonneg hc (sub_nonneg.mpr hsq)]
    _ ≤ Q (3*w) := hmalla (n+1)
    _ ≤ Q δ := hmono hw3

#print axioms covarianza_fisica
#print axioms preparacion_por_perdida
#print axioms margen_efectivo
#print axioms intervalo_del_margen
#print axioms factores_del_nucleo
#print axioms senal_del_testigo
#print axioms cota_de_la_senal
#print axioms fisher_acotada
#print axioms de_la_malla_al_continuo

end
end ReduccionFinitaGeneral
