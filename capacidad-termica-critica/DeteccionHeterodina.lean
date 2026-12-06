import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CapacidadOptica.DeteccionHeterodina

theorem error_raiz_le_error_cuadratico (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x - 1) ^ 2 ≤ (x - 1) ^ 2 := by
  have hs := Real.sqrt_nonneg x
  have he := Real.sq_sqrt hx
  have hf : x - 1 = (Real.sqrt x - 1) * (Real.sqrt x + 1) := by nlinarith
  have hunit : 1 ≤ (Real.sqrt x + 1) ^ 2 := by nlinarith
  calc
    (Real.sqrt x - 1) ^ 2
        ≤ (Real.sqrt x - 1) ^ 2 * (Real.sqrt x + 1) ^ 2 := by
          simpa using mul_le_mul_of_nonneg_left hunit (sq_nonneg (Real.sqrt x - 1))
    _ = (x - 1) ^ 2 := by rw [hf]; ring

theorem probabilidad_no_vacio (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) (k : ℕ) :
    1 - (1 - eta) ^ k ≤ (k : ℝ) * eta := by
  induction k with
  | zero => simp
  | succ k hk =>
    have hpow : (1 - eta) ^ k ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr h1) (by linarith)
    have hterm := mul_le_mul_of_nonneg_right hpow h0
    rw [pow_succ, Nat.cast_succ]
    nlinarith

theorem cota_serie_finita (a b : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (h0 : a 0 ≤ b 0) (hb : ∀ j, 0 ≤ b j)
    (hpaso : ∀ j, a (j + 1) ≤ b (j + 1) + u * b j) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), a j) ≤
      (1 + u) * (∑ j ∈ Finset.range (n + 1), b j) := by
  have hs : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), a j) ≤
      (∑ j ∈ Finset.range (k + 1), b j) + u * (∑ j ∈ Finset.range k, b j) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k hk =>
      simp only [Nat.succ_eq_add_one, Finset.sum_range_succ, mul_add]
      simp only [Finset.sum_range_succ] at hk
      linarith [hpaso k]
  calc
    _ ≤ _ := hs n
    _ ≤ _ := by
      rw [Finset.sum_range_succ b n]
      nlinarith [mul_nonneg hu (hb n)]

theorem conservacion_del_puerto_reservado (tau tau' eta0 : ℝ)
    (h : eta0 < tau) :
    (tau - eta0) * ((tau - tau') / (tau - eta0)) = tau - tau' ∧
      eta0 + (tau - eta0) * (1 - (tau - tau') / (tau - eta0)) = tau' := by
  have hne : tau - eta0 ≠ 0 := ne_of_gt (sub_pos.mpr h)
  constructor <;> field_simp

end CapacidadOptica.DeteccionHeterodina

#print axioms CapacidadOptica.DeteccionHeterodina.error_raiz_le_error_cuadratico
#print axioms CapacidadOptica.DeteccionHeterodina.probabilidad_no_vacio
#print axioms CapacidadOptica.DeteccionHeterodina.cota_serie_finita
#print axioms CapacidadOptica.DeteccionHeterodina.conservacion_del_puerto_reservado
