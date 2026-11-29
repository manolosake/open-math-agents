import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Reciprocal estimates for doubling sequences and Mersenne roots. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators

set_option maxHeartbeats 900000 in
theorem reciprocal_sum_of_doubling (F : Finset ℕ) {u : ℕ} (positive : 0 < u)
    (lower : ∀ r∈F, u ≤ r) (step : ∀ r ∈ F, ∀ s ∈ F, r < s → 2 * r ≤ s) :
    (∑ r∈F, (1:ℚ)/r) ≤ 2/(u:ℚ) := by
  induction F using Finset.strongInductionOn generalizing u with
  | _ F ih =>
    by_cases nonempty : F.Nonempty
    · let m := F.min' nonempty
      have hm : m∈F := Finset.min'_mem F nonempty
      have pos : 0 < m := positive.trans_le (lower m hm)
      have smaller (r : ℕ) (hr : r ∈ F.erase m) : 2 * m ≤ r := by
        have inF := Finset.mem_of_mem_erase hr
        have small := Finset.min'_le F r inF
        exact step m hm r inF (lt_of_le_of_ne small (Finset.ne_of_mem_erase hr).symm)
      have tail : (∑ r ∈ F.erase m, (1:ℚ)/r) ≤ 2/((2*m:ℕ):ℚ) :=
        ih (F.erase m) (Finset.erase_ssubset hm) (u:=2*m) (by omega) smaller
        (fun r hr s hs order => step r (Finset.mem_of_mem_erase hr) s (Finset.mem_of_mem_erase hs) order)
      calc
        _ = (∑ r ∈ F.erase m, (1:ℚ)/r) + 1/(m:ℚ) := (Finset.sum_erase_add F (fun r : ℕ => (1:ℚ)/r) hm).symm
        _ ≤ 2/((2*m:ℕ):ℚ) + 1/(m:ℚ) := add_le_add tail le_rfl
        _ = 2/(m:ℚ) := by
          have nz : (m:ℚ)≠0 := by exact_mod_cast pos.ne'
          push_cast
          (field_simp; ring)
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast positive)
          (by exact_mod_cast lower m hm)
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.sum_empty]
      positivity

theorem mersenne_reciprocal_tail (L : Finset ℕ) {H : ℕ} (positive : 0 < H)
    (floor : ∀ r∈L, H < r) (shape : ∀ r∈L, ∃ k : ℕ, r+1=2^k) :
    (∑ r∈L, 2/((r:ℚ)-1)) ≤ 4/(H:ℚ) := by
  let D := L.image fun r => r-1
  have lower (u : ℕ) (hu : u∈D) : H ≤ u := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
    have := floor r hr
    omega
  have doubling (u : ℕ) (hu : u∈D) (v : ℕ) (hv : v∈D) (order : u < v) : 2 * u ≤ v := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,hi⟩ := shape r hr
    obtain ⟨j,hj⟩ := shape s hs
    have exponents : i < j := by
      by_contra! rev
      have power := Nat.pow_le_pow_right (by decide : 0<2) rev
      omega
    have power := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i + 1 ≤ j)
    rw [pow_succ] at power
    omega
  have bound := reciprocal_sum_of_doubling D positive lower doubling
  have injective : ∀ a∈L, ∀ b∈L, a-1=b-1 → a=b := by
    intro a ha b hb eq
    have aa := floor a ha
    have bb := floor b hb
    omega
  have imageSum : (∑ r∈D, (1:ℚ)/r) = ∑ r∈L, (1:ℚ)/((r-1:ℕ):ℚ) := Finset.sum_image injective
  calc
    _ = 2*(∑ r∈L, (1:ℚ)/((r-1:ℕ):ℚ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have rpos := floor r hr
      rw [Nat.cast_sub (by omega : 1≤r)]
      simp only [Nat.cast_one]
      ring
    _ = 2*(∑ r∈D,(1:ℚ)/r) := by rw [imageSum]
    _ ≤ 2*(2/(H:ℚ)) := mul_le_mul_of_nonneg_left bound (by norm_num)
    _ = _ := by ring

end Erdos1052.ForcedCore
