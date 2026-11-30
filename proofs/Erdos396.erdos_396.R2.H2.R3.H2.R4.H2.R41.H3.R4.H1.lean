import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4
import Mathlib.Data.Nat.Choose.Factorization

/-! A carry for the central binomial coefficient lies above the units digit. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4.H1 := by
  intro p n i hp hi hin hdiv hb
  have hmod : n % p = i := by
    calc
      n % p = (n - i + i) % p := congrArg (· % p) (by omega)
      _ = i := by
        rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdiv, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : i < p)]
  let b := Nat.log p (n + n) + 1
  have carry := Nat.factorization_choose' (n := n) (k := n) (b := b) hp (by dsimp [b]; omega)
  have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hb
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, carry] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hrange, hcarry⟩ := Finset.mem_filter.mp hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hrange).1
  have hj2 : 2 ≤ j := by
    by_contra! ht
    have hjone : j = 1 := by omega
    rw [hjone, pow_one, hmod] at hcarry
    omega
  refine ⟨j, hj2, ?_⟩
  let d := p ^ j
  have hd : 0 < d := pow_pos hp.pos _
  have hrest : d ≤ n % d + n % d := hcarry
  have hsum := Nat.mod_add_div n d
  have hprod : (2 * (n / d) + 1) * d ≤ 2 * n := by
    calc
      _ = (d * (n / d) + d * (n / d)) + d := by ring
      _ ≤ (d * (n / d) + d * (n / d)) + (n % d + n % d) :=
        Nat.add_le_add_left hrest _
      _ = _ := by omega
  exact (Nat.le_div_iff_mul_le hd).2 hprod
