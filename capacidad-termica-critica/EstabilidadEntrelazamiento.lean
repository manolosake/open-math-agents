import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CapacidadOptica.Estabilidad

theorem comparacion_de_efectos {ι : Type*} (s : Finset ι) (w l m : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ 1) :
    (∑ i ∈ s, w i * l i * m i) ^ 2 ≤
      (∑ i ∈ s, w i * (l i)^2) * ∑ i ∈ s, w i * m i := by
  have hf : ∀ i ∈ s, 0 ≤ w i * (l i)^2 :=
    fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hg : ∀ i ∈ s, 0 ≤ w i * (m i)^2 :=
    fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsq : ∀ i ∈ s, (w i * l i * m i)^2 =
      (w i * (l i)^2) * (w i * (m i)^2) := by
    intro i _
    ring
  apply (Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s hf hg hsq).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg hf)
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  nlinarith [mul_nonneg (hm i hi).1 (sub_nonneg.mpr (hm i hi).2)]

theorem envolvente_de_prueba (a b c t : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) (h : a^2 ≤ c*b) : a-t*b ≤ c/(4*t) := by
  apply (le_div_iff₀ (by linarith : 0 < 4*t)).2
  rcases hb.eq_or_lt with hz | hpos
  · rw [← hz] at h ⊢
    have ha : a = 0 := by nlinarith [sq_nonneg a]
    simpa [ha] using hc
  · have hmul : ((a - t*b)*(4*t))*b ≤ c*b := by
      nlinarith [sq_nonneg (a-2*t*b)]
    exact le_of_mul_le_mul_right hmul hpos

theorem denominador_gaussiano (δ : ℝ) (h : δ < 1) :
    (1-δ)^2 * (2/(1-δ)-1) = 1-δ^2 := by
  have hne : 1-δ ≠ 0 := ne_of_gt (sub_pos.mpr h)
  field_simp
  ring

theorem margen_reconstruido (eta v : ℝ) (h : 0 < eta) :
    ((1+2*eta)*v/3)/(2+1/eta) = eta*v/3 := by
  have hd : 2*eta+1 ≠ 0 := by linarith
  have he : eta ≠ 0 := ne_of_gt h
  field_simp
  ring

theorem maximo_de_pares (eta : ℝ) (h : eta ≤ 1) :
    eta*(2-eta)^2/27 ≤ 32/729 := by
  have hpos : 0 ≤ 8/3-eta := by linarith
  nlinarith [mul_nonneg (sq_nonneg (eta-2/3)) hpos]

theorem pares_a_media_potencia : (1/2 : ℝ)*(2-1/2)^2/27 = 1/24 := by
  norm_num

end CapacidadOptica.Estabilidad

#print axioms CapacidadOptica.Estabilidad.comparacion_de_efectos
#print axioms CapacidadOptica.Estabilidad.envolvente_de_prueba
#print axioms CapacidadOptica.Estabilidad.denominador_gaussiano
#print axioms CapacidadOptica.Estabilidad.margen_reconstruido
#print axioms CapacidadOptica.Estabilidad.maximo_de_pares
#print axioms CapacidadOptica.Estabilidad.pares_a_media_potencia
