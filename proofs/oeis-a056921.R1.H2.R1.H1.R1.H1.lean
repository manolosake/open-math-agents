import OMAReductions.R_oeis_a056921_R1_H2_R1_H1_R1

open OMA.S_oeis_a056921 OMA.R_oeis_a056921_R1_H2_R1

private theorem shifted_dvd (m r k : ℕ) (hm : Odd m) :
    m ∣ a (k + 4 * m * r) ↔ m ∣ a k := by
  constructor
  · intro h
    exact (ZMod.natCast_eq_zero_iff _ _).mp
      (cast_zero m r k hm ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  · intro h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [shift m r k hm, (ZMod.natCast_eq_zero_iff _ _).mpr h, mul_zero]

private theorem five_part (m : ℕ) (hm : Odd m) :
    5 ∣ a (5 * m - 1) ↔ m % 4 = 1 := by
  have hodd := Nat.odd_iff.mp hm
  rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with h | h
  · rw [show 5 * m - 1 = 4 + 4 * 5 * (m / 4) by omega,
        shifted_dvd 5 (m / 4) 4 (by decide)]
    exact iff_of_true (by decide) h
  · rw [show 5 * m - 1 = 14 + 4 * 5 * (m / 4) by omega,
        shifted_dvd 5 (m / 4) 14 (by decide)]
    exact iff_of_false (by decide) (by omega)

theorem OMA.solution : OMA.R_oeis_a056921_R1_H2_R1_H1_R1.H1 := by
  intro m hm hfive
  have hmpos : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hmdiv : m ∣ a (5 * m - 1) ↔ m ∣ a (m - 1) := by
    rw [show 5 * m - 1 = (m - 1) + 4 * m * 1 by omega]
    exact shifted_dvd m 1 (m - 1) hm
  have hcop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hfive
  constructor
  · intro h
    exact ⟨(five_part m hm).mp ((dvd_mul_right 5 m).trans h),
      hmdiv.mp ((dvd_mul_left m 5).trans h)⟩
  · rintro ⟨hr, hd⟩
    exact hcop.mul_dvd_of_dvd_of_dvd ((five_part m hm).mpr hr) (hmdiv.mpr hd)
