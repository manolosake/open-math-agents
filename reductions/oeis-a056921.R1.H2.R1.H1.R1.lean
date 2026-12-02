import OMAReductions.R_oeis_a056921_R1_H2_R1

namespace OMA.R_oeis_a056921_R1_H2_R1_H1_R1

open OMA.S_oeis_a056921

/-- Descent by a factor of five, with an exact test at the discarded factor. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → ¬ 5 ∣ m →
    (5 * m ∣ a (5 * m - 1) ↔ m % 4 = 1 ∧ m ∣ a (m - 1))

/-- The cofactor is smaller and free of all small odd divisors, including five. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → m % 4 = 1 →
    (∀ d : ℕ, Odd d → 3 ≤ d → d ≤ 999 → ¬ d ∣ m) → ¬ m ∣ a (m - 1)

theorem main : H1 → H2 → OMA.R_oeis_a056921_R1_H2_R1.H1 := by
  intro descend cofactor n ho hn hcomp hfive hsmall
  obtain ⟨m, rfl⟩ := hfive
  have hm : Odd m := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
  have hm1 : 1 < m := by
    by_contra! h
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · norm_num at hn
    · exact hcomp (by decide)
  have hnot5 : ¬ 5 ∣ m := by
    rintro ⟨k, hk⟩
    apply hsmall 25 (by decide) (by decide) (by decide) (by decide)
    exact ⟨k, by omega⟩
  intro hd
  obtain ⟨hmod, hmdiv⟩ := (descend m hm hnot5).mp hd
  apply cofactor m hm1 hmod _ hmdiv
  intro d hdodd hd3 hd999 hdm
  by_cases h : d = 5
  · exact hnot5 (h ▸ hdm)
  · exact hsmall d hdodd hd3 hd999 h (dvd_mul_of_dvd_right hdm 5)

end OMA.R_oeis_a056921_R1_H2_R1_H1_R1
