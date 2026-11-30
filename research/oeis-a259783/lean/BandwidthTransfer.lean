import Mathlib

namespace BandwidthTransfer
open Polynomial

/-- Cayley--Hamilton in scalar recurrence form, for any entry of powers of a rational transfer. -/
theorem entry_recurrence {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (i₀ j₀ : Fin d) :
    ∃ c : Fin d → ℚ, ∀ n, (M^(n+d)) i₀ j₀ = ∑ j : Fin d,c j*(M^(n+j.val)) i₀ j₀ := by
  classical
  let P := M.charpoly
  have degree : P.natDegree=d := by simp [P]
  have top : P.coeff d=1 := by rw [←degree]; exact M.charpoly_monic.coeff_natDegree
  have split : P = ∑ j ∈ Finset.range d,C (P.coeff j)*X^j + C (P.coeff d)*X^d := by
    nth_rw 1 [P.as_sum_range_C_mul_X_pow]
    rw [degree,Finset.sum_range_succ]
  have van := M.aeval_self_charpoly
  change aeval M P=0 at van
  rw [split] at van
  simp only [map_add,map_sum,map_mul,aeval_C,map_pow,aeval_X,top,map_one,one_mul] at van
  refine ⟨fun j => -(P.coeff j),?_⟩
  intro n
  have m : M^(n+d)= -(∑ j ∈ Finset.range d,(P.coeff j) • M^(n+j)) := by
    have raw : (∑ j ∈ Finset.range d,(P.coeff j) • M^j) + M^d=0 := by
      simpa only [Algebra.smul_def] using van
    have power : M^d= -(∑ j ∈ Finset.range d,(P.coeff j) • M^j) := by
      apply eq_neg_iff_add_eq_zero.mpr
      rwa [add_comm]
    calc
      M^(n+d) = M^d*M^n := by rw [←pow_add,Nat.add_comm]
      _ = _ := by
        rw [power,neg_mul,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_mul_assoc,←pow_add,Nat.add_comm j n]
  have entry := congrArg (fun A : Matrix (Fin d) (Fin d) ℚ => A i₀ j₀) m
  simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at entry
  calc
    (M^(n+d)) i₀ j₀ = -(∑ j ∈ Finset.range d, P.coeff j * (M^(n+j)) i₀ j₀) := entry
    _ = ∑ j ∈ Finset.range d, -P.coeff j * (M^(n+j)) i₀ j₀ := by
      simp only [neg_mul,Finset.sum_neg_distrib]
    _ = _ := (Fin.sum_univ_eq_sum_range (fun z : ℕ => -P.coeff z * (M^(n+z)) i₀ j₀) d).symm

end BandwidthTransfer
