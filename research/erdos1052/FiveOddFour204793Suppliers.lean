import research.erdos1052.FiveOddFourFifthExponent
import research.erdos1052.FiveDenseSmallSupport

/-! The ordinary successor of 204793 after its two seed obstructions. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)

private theorem power2 : (2:ZMod 204793)^17066=204792 := by
  have step1 : (2:ZMod 204793)^1=2 := by simp
  have step2 : (2:ZMod 204793)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) step1 (by decide +kernel)
  have step4 : (2:ZMod 204793)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) step2 (by decide +kernel)
  have step8 : (2:ZMod 204793)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) step4 (by decide +kernel)
  have step16 : (2:ZMod 204793)^16=65536 :=
    dense_square_append_digit (n:=8) (bit:=0) step8 (by decide +kernel)
  have step33 : (2:ZMod 204793)^33=97000 :=
    dense_square_append_digit (n:=16) (bit:=1) step16 (by decide +kernel)
  have step66 : (2:ZMod 204793)^66=195201 :=
    dense_square_append_digit (n:=33) (bit:=0) step33 (by decide +kernel)
  have step133 : (2:ZMod 204793)^133=108814 :=
    dense_square_append_digit (n:=66) (bit:=1) step66 (by decide +kernel)
  have step266 : (2:ZMod 204793)^266=174508 :=
    dense_square_append_digit (n:=133) (bit:=0) step133 (by decide +kernel)
  have step533 : (2:ZMod 204793)^533=31549 :=
    dense_square_append_digit (n:=266) (bit:=1) step266 (by decide +kernel)
  have step1066 : (2:ZMod 204793)^1066=45421 :=
    dense_square_append_digit (n:=533) (bit:=0) step533 (by decide +kernel)
  have step2133 : (2:ZMod 204793)^2133=169911 :=
    dense_square_append_digit (n:=1066) (bit:=1) step1066 (by decide +kernel)
  have step4266 : (2:ZMod 204793)^4266=78711 :=
    dense_square_append_digit (n:=2133) (bit:=0) step2133 (by decide +kernel)
  have step8533 : (2:ZMod 204793)^8533=47370 :=
    dense_square_append_digit (n:=4266) (bit:=1) step4266 (by decide +kernel)
  have step17066 : (2:ZMod 204793)^17066=204792 :=
    dense_square_append_digit (n:=8533) (bit:=0) step8533 (by decide +kernel)
  exact step17066

private theorem power5 : (5:ZMod 204793)^9752=29191 := by
  have step1 : (5:ZMod 204793)^1=5 := by simp
  have step2 : (5:ZMod 204793)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) step1 (by decide +kernel)
  have step4 : (5:ZMod 204793)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) step2 (by decide +kernel)
  have step9 : (5:ZMod 204793)^9=109988 :=
    dense_square_append_digit (n:=4) (bit:=1) step4 (by decide +kernel)
  have step19 : (5:ZMod 204793)^19=164205 :=
    dense_square_append_digit (n:=9) (bit:=1) step9 (by decide +kernel)
  have step38 : (5:ZMod 204793)^38=30852 :=
    dense_square_append_digit (n:=19) (bit:=0) step19 (by decide +kernel)
  have step76 : (5:ZMod 204793)^76=172833 :=
    dense_square_append_digit (n:=38) (bit:=0) step38 (by decide +kernel)
  have step152 : (5:ZMod 204793)^152=138909 :=
    dense_square_append_digit (n:=76) (bit:=0) step76 (by decide +kernel)
  have step304 : (5:ZMod 204793)^304=113821 :=
    dense_square_append_digit (n:=152) (bit:=0) step152 (by decide +kernel)
  have step609 : (5:ZMod 204793)^609=74305 :=
    dense_square_append_digit (n:=304) (bit:=1) step304 (by decide +kernel)
  have step1219 : (5:ZMod 204793)^1219=68725 :=
    dense_square_append_digit (n:=609) (bit:=1) step609 (by decide +kernel)
  have step2438 : (5:ZMod 204793)^2438=189459 :=
    dense_square_append_digit (n:=1219) (bit:=0) step1219 (by decide +kernel)
  have step4876 : (5:ZMod 204793)^4876=29192 :=
    dense_square_append_digit (n:=2438) (bit:=0) step2438 (by decide +kernel)
  have step9752 : (5:ZMod 204793)^9752=29191 :=
    dense_square_append_digit (n:=4876) (bit:=0) step4876 (by decide +kernel)
  exact step9752

set_option maxRecDepth 16000 in
theorem five_odd_four_204793_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (four : e%8=4) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (present : 204793∈P) :
    ∃ r∈P, 204793∣r+1 ∧ (r=16383439 ∨ 91337677≤r) := by
  have binaryNeg : (2:ZMod 204793)^17066=-1 := power2.trans (by decide +kernel)
  have noBinary := odd_binary_blocked_by_negative_even_power (a:=a) binaryNeg (by decide) odd (by decide)
  have e3 := five_odd_four_three_not_dvd_fifth_exponent prime balance four no2mod3
  have period : (5:ZMod 204793)^(3*9752)=1 := by
    rw [Nat.mul_comm 3 9752,pow_mul,power5]
    decide +kernel
  have short : (5:ZMod 204793)^9752≠1 := by
    rw [power5]
    decide +kernel
  have noFive : ¬204793∣1+5^e := by
    simpa only [Nat.add_comm 1 (5^e)] using no_seed_of_three_in_order (b:=5) e3 period short
  have table : ∀ j : Fin 446, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=80 ∨ ∃ d∈({5,7,11,17,19,41,73,107,1787,3637}:Finset ℕ),
        1<d ∧ d<204793*j.val-1 ∧ d∣204793*j.val-1 := by decide +kernel
  exact five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core present
    (by decide) (by decide) noBinary noFive table

end Erdos1052.ForcedCore
