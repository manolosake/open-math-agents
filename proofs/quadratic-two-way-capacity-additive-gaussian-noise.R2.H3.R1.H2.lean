import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H3_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
Credit: @manolosake
Double-count zero syndromes over codes and nonzero input differences.
The identity word is missing from both sets. Replacing their exact
ratio by 1/D is therefore an upper bound.
-/

theorem OMA.solution : OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H3_R1.H2 := by
  intro v m D hD T Z sizes orbit u
  let hit : Fin (v+1) → ℝ := fun a => if a ∈ Z then 1 else 0
  let freq : Fin (v+1) → ℝ := fun a => ∑ c, hit (T c a)
  have constant : ∀ z, freq z = freq u := by
    intro z
    obtain ⟨e, he⟩ := orbit u z
    exact Fintype.sum_equiv e (fun c => hit (T c z)) (fun c => hit (T c u))
      (fun c => congrArg hit (he c).symm)
  have col : ∀ c, ∑ z, hit (T c z) = (Z.card : ℝ) := by
    intro c
    rw [Equiv.sum_comp (T c) hit]
    simp only [hit, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have double : ((v : ℝ)+1) * freq u = ((m : ℝ)+1) * Z.card := by
    calc
      _ = ∑ _ : Fin (v+1), freq u := by simp
      _ = ∑ z, freq z := Finset.sum_congr rfl fun z _ => (constant z).symm
      _ = ∑ c, ∑ z, hit (T c z) := Finset.sum_comm
      _ = _ := by simp only [col, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have card : (Z.card : ℝ) * D ≤ (v:ℝ)+1 := by
    have id : ((Z.card : ℝ) + 1) * D = (v:ℝ) + 2 := by exact_mod_cast sizes
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith only [id, hd]
  change freq u ≤ ((m : ℝ)+1)/D
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < D)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (v:ℝ)+1)
  rw [← mul_assoc, double, mul_assoc, mul_comm ((v:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left card (by positivity)
