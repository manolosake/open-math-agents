import research.erdos1052.FiveOddFourDeepChainMissing102397At29179Certificate
import research.erdos1052.FiveDenseSmallSupport

/-! The unique supplier of 51199 and its next ordinary supplier bounds. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem binaryPower102397 : (2:ZMod 102397)^51198=-1 := by
  have step1 : (2:ZMod 102397)^1=2 := by simp
  have step3 : (2:ZMod 102397)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) step1 (by decide +kernel)
  have step6 : (2:ZMod 102397)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) step3 (by decide +kernel)
  have step12 : (2:ZMod 102397)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) step6 (by decide +kernel)
  have step24 : (2:ZMod 102397)^24=86505 :=
    dense_square_append_digit (n:=12) (bit:=0) step12 (by decide +kernel)
  have step49 : (2:ZMod 102397)^49=89324 :=
    dense_square_append_digit (n:=24) (bit:=1) step24 (by decide +kernel)
  have step99 : (2:ZMod 102397)^99=5472 :=
    dense_square_append_digit (n:=49) (bit:=1) step49 (by decide +kernel)
  have step199 : (2:ZMod 102397)^199=85720 :=
    dense_square_append_digit (n:=99) (bit:=1) step99 (by decide +kernel)
  have step399 : (2:ZMod 102397)^399=24154 :=
    dense_square_append_digit (n:=199) (bit:=1) step199 (by decide +kernel)
  have step799 : (2:ZMod 102397)^799=17617 :=
    dense_square_append_digit (n:=399) (bit:=1) step399 (by decide +kernel)
  have step1599 : (2:ZMod 102397)^1599=89161 :=
    dense_square_append_digit (n:=799) (bit:=1) step799 (by decide +kernel)
  have step3199 : (2:ZMod 102397)^3199=83255 :=
    dense_square_append_digit (n:=1599) (bit:=1) step1599 (by decide +kernel)
  have step6399 : (2:ZMod 102397)^6399=79396 :=
    dense_square_append_digit (n:=3199) (bit:=1) step3199 (by decide +kernel)
  have step12799 : (2:ZMod 102397)^12799=23801 :=
    dense_square_append_digit (n:=6399) (bit:=1) step6399 (by decide +kernel)
  have step25599 : (2:ZMod 102397)^25599=54794 :=
    dense_square_append_digit (n:=12799) (bit:=1) step12799 (by decide +kernel)
  have step51198 : (2:ZMod 102397)^51198=102396 :=
    dense_square_append_digit (n:=25599) (bit:=0) step25599 (by decide +kernel)
  exact step51198.trans (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_102397_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (present : 102397∈P) :
    ∃ r∈P, 102397∣r+1 ∧ (r=204793 ∨ 20479399≤r) := by
  have noBinary : ¬102397∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power binaryPower102397 (by decide) odd (by decide)
  have noFive : ¬102397∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣102397-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ present).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  have table : ∀ j : Fin 200, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({5,7,13,17,41,131}:Finset ℕ),
        1<d ∧ d<102397*j.val-1 ∧ d∣102397*j.val-1 := by decide +kernel
  exact five_odd_four_supplier_with_cofactor_cases prime balance no2mod3 core present
    (by decide) (by decide) noBinary noFive table

theorem five_odd_four_51199_supplied_by_102397_with_large_supplier_of_19477 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p) :
    51199∈P ∧ 102397∈P ∧ (∀ r∈P, 51199∣r+1 → r=102397) ∧
      (∃ r∈P, 102397∣r+1 ∧ (r=204793 ∨ 20479399≤r)) := by
  have present : 102397∈P := by
    by_contra absent
    exact five_odd_four_deep_chain_excludes_absence_of_102397_at_29179
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477 absent
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have p51199 := close 51199 (by norm_num) (by decide) (by decide) 102397 present (by decide)
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  refine ⟨p51199,present,?_,five_odd_four_102397_supplier_cases prime balance odd fourDvd no2mod3 core present⟩
  intro r hr div
  exact unique 51199 (prime _ p51199).1 (by decide) (by decide) r hr 102397 present div (by decide)

end Erdos1052.ForcedCore
