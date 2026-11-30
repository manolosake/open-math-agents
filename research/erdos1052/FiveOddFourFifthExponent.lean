import research.erdos1052.FiveOddFour5839Next

/-! A factor of the fifth seed excludes multiples of three when the exponent is four modulo eight. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 16000 in
theorem five_odd_four_three_not_dvd_fifth_exponent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : e%8=4) (no2mod3 : ∀ p∈P,p%3≠2) : ¬3∣e := by
  intro three
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  have twelve : 12∣e := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 3 4) three fourDvd
  obtain ⟨m,hm⟩ := twelve
  have oddM : Odd m := Nat.odd_iff.mpr (by omega)
  have period : (5:ZMod 390001)^12=-1 := by decide +kernel
  have seed : 390001∣1+5^e := by
    apply (ZMod.natCast_eq_zero_iff (1+5^e) 390001).mp
    push_cast
    rw [hm,pow_mul,period,oddM.neg_one_pow]
    exact add_neg_cancel 1
  obtain ⟨close,_,_,_,_,_,fifthMem,_⟩ := facts prime (hK5 e) balance
  have p390001 := fifthMem 390001 (by norm_num) (by decide) (by decide) seed
  have p109 := close 109 (by norm_num) (by decide) (by decide) 390001 p390001 (by decide)
  have p11 := close 11 (by decide) (by decide) (by decide) 109 p109 (by decide)
  exact no2mod3 11 p11 (by decide)

end Erdos1052.ForcedCore
