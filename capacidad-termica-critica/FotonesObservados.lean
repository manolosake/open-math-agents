import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CapacidadOptica.FotonesObservados

noncomputable section

def media (lam D : ℝ) : ℝ := D + lam ^ 2 / (1 - lam ^ 2)

def correlacion (lam D : ℝ) : ℝ := D + lam / (1 - lam ^ 2)

def denominador (lam D : ℝ) : ℝ := 1 + 2 * D * (1 - lam)

def determinante (lam D : ℝ) : ℝ :=
  (media lam D + 1) ^ 2 - correlacion lam D ^ 2

theorem margen (lam D : ℝ) (h₁ : 1 - lam ^ 2 ≠ 0) (h₂ : 1 + lam ≠ 0) :
    correlacion lam D - media lam D = lam / (1 + lam) := by
  unfold correlacion media
  field_simp [h₁, h₂]
  ring

theorem determinante_exacto (lam D : ℝ) (h : 1 - lam ^ 2 ≠ 0) :
    determinante lam D = denominador lam D / (1 - lam ^ 2) := by
  unfold determinante media correlacion denominador
  field_simp [h]
  ring

theorem coeficiente_diagonal (lam D : ℝ)
    (h₁ : 1 - lam ^ 2 ≠ 0) (h₂ : denominador lam D ≠ 0) :
    1 - (media lam D + 1) / determinante lam D =
      D * (1 - lam) ^ 2 / denominador lam D := by
  rw [determinante_exacto lam D h₁]
  unfold media
  field_simp [h₁, h₂]
  unfold denominador
  ring

theorem coeficiente_cruzado (lam D : ℝ)
    (h₁ : 1 - lam ^ 2 ≠ 0) (h₂ : denominador lam D ≠ 0) :
    correlacion lam D / determinante lam D =
      lam + D * (1 - lam) ^ 2 / denominador lam D := by
  rw [determinante_exacto lam D h₁]
  unfold correlacion
  field_simp [h₁, h₂]
  unfold denominador
  ring

end

end CapacidadOptica.FotonesObservados
