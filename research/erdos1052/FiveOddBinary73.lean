import research.erdos1052.FiveOddSupplierEdges

/-! The binary exponent cannot be divisible by 73 in the no-two-mod-three case. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_binary_excludes_73 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) : ¬73∣a := by
  rintro ⟨k, hk⟩
  have parity := Nat.odd_iff.mp odd
  rw [hk, Nat.mul_mod] at parity
  have residue : a%146=73 := by omega
  have witness : 1753∣1+(2:ℕ)^73 := by decide +kernel
  have lifted := witness.trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=73) residue)
  obtain ⟨close, seed, _, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have h1753 := seed 1753 (by norm_num) (by decide) (by decide)
    (by simpa only [Nat.add_comm 1 (2^a)] using lifted)
  have h877 := close 877 (by norm_num) (by decide) (by decide) 1753 h1753 (by decide)
  have h439 := close 439 (by norm_num) (by decide) (by decide) 877 h877 (by decide)
  exact no2mod3 11 (close 11 (by decide) (by decide) (by decide) 439 h439 (by decide)) (by decide)

end Erdos1052.ForcedCore
