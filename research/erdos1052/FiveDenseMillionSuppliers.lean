import research.erdos1052.FiveDenseMillionPrefix
import research.erdos1052.FiveDenseBinarySize
import research.erdos1052.FiveDenseFiveSieve

/-! Seed exclusions for exterior primes in the larger support interval. -/

namespace Erdos1052.DenseSmallSupport

open scoped BigOperators

set_option maxRecDepth 12000 in
private theorem dense_order_witness_81853_2 : orderOf ((2:ZMod 81853)^1436)=19 := by
  have powEq0 : (2:ZMod 81853)^1=2 := by simp
  have powEq1 : (2:ZMod 81853)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 81853)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 81853)^11=2048 :=
    dense_square_append_digit (n:=5) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 81853)^22=19801 :=
    dense_square_append_digit (n:=11) (bit:=0) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 81853)^44=3731 :=
    dense_square_append_digit (n:=22) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 81853)^89=10702 :=
    dense_square_append_digit (n:=44) (bit:=1) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 81853)^179=40914 :=
    dense_square_append_digit (n:=89) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 81853)^359=41239 :=
    dense_square_append_digit (n:=179) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 81853)^718=77193 :=
    dense_square_append_digit (n:=359) (bit:=0) powEq8 (by decide +kernel)
  have powEq : (2:ZMod 81853)^1436=24555 :=
    dense_square_append_digit (n:=718) (bit:=0) powEq9 (by decide +kernel)
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=19) (n:=0) (x:=(24555:ZMod 81853))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_102397_2 : orderOf ((2:ZMod 102397)^636)=23 := by
  have powEq0 : (2:ZMod 102397)^1=2 := by simp
  have powEq1 : (2:ZMod 102397)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 102397)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 102397)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 102397)^19=12303 :=
    dense_square_append_digit (n:=9) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 102397)^39=42086 :=
    dense_square_append_digit (n:=19) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 102397)^79=38577 :=
    dense_square_append_digit (n:=39) (bit:=1) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 102397)^159=98656 :=
    dense_square_append_digit (n:=79) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 102397)^318=69089 :=
    dense_square_append_digit (n:=159) (bit:=0) powEq7 (by decide +kernel)
  have powEq : (2:ZMod 102397)^636=53766 :=
    dense_square_append_digit (n:=318) (bit:=0) powEq8 (by decide +kernel)
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=23) (n:=0) (x:=(53766:ZMod 102397))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_127849_2 : orderOf ((2:ZMod 127849)^9132)=7 := by
  have powEq0 : (2:ZMod 127849)^1=2 := by simp
  have powEq1 : (2:ZMod 127849)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 127849)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 127849)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 127849)^17=3223 :=
    dense_square_append_digit (n:=8) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 127849)^35=63920 :=
    dense_square_append_digit (n:=17) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 127849)^71=63965 :=
    dense_square_append_digit (n:=35) (bit:=1) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 127849)^142=97527 :=
    dense_square_append_digit (n:=71) (bit:=0) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 127849)^285=123050 :=
    dense_square_append_digit (n:=142) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 127849)^570=17581 :=
    dense_square_append_digit (n:=285) (bit:=0) powEq8 (by decide +kernel)
  have powEq10 : (2:ZMod 127849)^1141=33207 :=
    dense_square_append_digit (n:=570) (bit:=1) powEq9 (by decide +kernel)
  have powEq11 : (2:ZMod 127849)^2283=14448 :=
    dense_square_append_digit (n:=1141) (bit:=1) powEq10 (by decide +kernel)
  have powEq12 : (2:ZMod 127849)^4566=95136 :=
    dense_square_append_digit (n:=2283) (bit:=0) powEq11 (by decide +kernel)
  have powEq : (2:ZMod 127849)^9132=44239 :=
    dense_square_append_digit (n:=4566) (bit:=0) powEq12 (by decide +kernel)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=7) (n:=0) (x:=(44239:ZMod 127849))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_127849_5 : (5:ZMod 127849)^(1*5327)=1 := by
  have powWin0 : (5:ZMod 127849)^1=5 := by simp
  have powWin1 : (5:ZMod 127849)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) powWin0 (by decide +kernel)
  have powWin2 : (5:ZMod 127849)^5=3125 :=
    dense_square_append_digit (n:=2) (bit:=1) powWin1 (by decide +kernel)
  have powWin3 : (5:ZMod 127849)^10=49101 :=
    dense_square_append_digit (n:=5) (bit:=0) powWin2 (by decide +kernel)
  have powWin4 : (5:ZMod 127849)^20=59608 :=
    dense_square_append_digit (n:=10) (bit:=0) powWin3 (by decide +kernel)
  have powWin5 : (5:ZMod 127849)^41=54827 :=
    dense_square_append_digit (n:=20) (bit:=1) powWin4 (by decide +kernel)
  have powWin6 : (5:ZMod 127849)^83=71205 :=
    dense_square_append_digit (n:=41) (bit:=1) powWin5 (by decide +kernel)
  have powWin7 : (5:ZMod 127849)^166=44232 :=
    dense_square_append_digit (n:=83) (bit:=0) powWin6 (by decide +kernel)
  have powWin8 : (5:ZMod 127849)^332=124426 :=
    dense_square_append_digit (n:=166) (bit:=0) powWin7 (by decide +kernel)
  have powWin9 : (5:ZMod 127849)^665=29803 :=
    dense_square_append_digit (n:=332) (bit:=1) powWin8 (by decide +kernel)
  have powWin10 : (5:ZMod 127849)^1331=3332 :=
    dense_square_append_digit (n:=665) (bit:=1) powWin9 (by decide +kernel)
  have powWin11 : (5:ZMod 127849)^2663=24654 :=
    dense_square_append_digit (n:=1331) (bit:=1) powWin10 (by decide +kernel)
  have powWin : (5:ZMod 127849)^5327=1 :=
    dense_square_append_digit (n:=2663) (bit:=1) powWin11 (by decide +kernel)
  exact powWin

set_option maxRecDepth 12000 in
private theorem dense_order_witness_204517_2 : orderOf ((2:ZMod 204517)^15732)=13 := by
  have powEq0 : (2:ZMod 204517)^1=2 := by simp
  have powEq1 : (2:ZMod 204517)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 204517)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 204517)^15=32768 :=
    dense_square_append_digit (n:=7) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 204517)^30=27574 :=
    dense_square_append_digit (n:=15) (bit:=0) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 204517)^61=67057 :=
    dense_square_append_digit (n:=30) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 204517)^122=130487 :=
    dense_square_append_digit (n:=61) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 204517)^245=202219 :=
    dense_square_append_digit (n:=122) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 204517)^491=131241 :=
    dense_square_append_digit (n:=245) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 204517)^983=170233 :=
    dense_square_append_digit (n:=491) (bit:=1) powEq8 (by decide +kernel)
  have powEq10 : (2:ZMod 204517)^1966=33457 :=
    dense_square_append_digit (n:=983) (bit:=0) powEq9 (by decide +kernel)
  have powEq11 : (2:ZMod 204517)^3933=98616 :=
    dense_square_append_digit (n:=1966) (bit:=1) powEq10 (by decide +kernel)
  have powEq12 : (2:ZMod 204517)^7866=127589 :=
    dense_square_append_digit (n:=3933) (bit:=0) powEq11 (by decide +kernel)
  have powEq : (2:ZMod 204517)^15732=13272 :=
    dense_square_append_digit (n:=7866) (bit:=0) powEq12 (by decide +kernel)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=13) (n:=0) (x:=(13272:ZMod 204517))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_204793_2 : orderOf ((2:ZMod 204793)^4876)=7 := by
  have powEq0 : (2:ZMod 204793)^1=2 := by simp
  have powEq1 : (2:ZMod 204793)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 204793)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 204793)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 204793)^19=114702 :=
    dense_square_append_digit (n:=9) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 204793)^38=32105 :=
    dense_square_append_digit (n:=19) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 204793)^76=7856 :=
    dense_square_append_digit (n:=38) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 204793)^152=74043 :=
    dense_square_append_digit (n:=76) (bit:=0) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 204793)^304=57239 :=
    dense_square_append_digit (n:=152) (bit:=0) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 204793)^609=49414 :=
    dense_square_append_digit (n:=304) (bit:=1) powEq8 (by decide +kernel)
  have powEq10 : (2:ZMod 204793)^1219=197707 :=
    dense_square_append_digit (n:=609) (bit:=1) powEq9 (by decide +kernel)
  have powEq11 : (2:ZMod 204793)^2438=37111 :=
    dense_square_append_digit (n:=1219) (bit:=0) powEq10 (by decide +kernel)
  have powEq : (2:ZMod 204793)^4876=198189 :=
    dense_square_append_digit (n:=2438) (bit:=0) powEq11 (by decide +kernel)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=7) (n:=0) (x:=(198189:ZMod 204793))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_204793_5 : orderOf ((5:ZMod 204793)^9752)=3 := by
  have powEq0 : (5:ZMod 204793)^1=5 := by simp
  have powEq1 : (5:ZMod 204793)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (5:ZMod 204793)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (5:ZMod 204793)^9=109988 :=
    dense_square_append_digit (n:=4) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (5:ZMod 204793)^19=164205 :=
    dense_square_append_digit (n:=9) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (5:ZMod 204793)^38=30852 :=
    dense_square_append_digit (n:=19) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (5:ZMod 204793)^76=172833 :=
    dense_square_append_digit (n:=38) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (5:ZMod 204793)^152=138909 :=
    dense_square_append_digit (n:=76) (bit:=0) powEq6 (by decide +kernel)
  have powEq8 : (5:ZMod 204793)^304=113821 :=
    dense_square_append_digit (n:=152) (bit:=0) powEq7 (by decide +kernel)
  have powEq9 : (5:ZMod 204793)^609=74305 :=
    dense_square_append_digit (n:=304) (bit:=1) powEq8 (by decide +kernel)
  have powEq10 : (5:ZMod 204793)^1219=68725 :=
    dense_square_append_digit (n:=609) (bit:=1) powEq9 (by decide +kernel)
  have powEq11 : (5:ZMod 204793)^2438=189459 :=
    dense_square_append_digit (n:=1219) (bit:=0) powEq10 (by decide +kernel)
  have powEq12 : (5:ZMod 204793)^4876=29192 :=
    dense_square_append_digit (n:=2438) (bit:=0) powEq11 (by decide +kernel)
  have powEq : (5:ZMod 204793)^9752=29191 :=
    dense_square_append_digit (n:=4876) (bit:=0) powEq12 (by decide +kernel)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=3) (n:=0) (x:=(29191:ZMod 204793))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_255649_2 : orderOf ((2:ZMod 255649)^7989)=16 := by
  have powEq0 : (2:ZMod 255649)^1=2 := by simp
  have powEq1 : (2:ZMod 255649)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 255649)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 255649)^15=32768 :=
    dense_square_append_digit (n:=7) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 255649)^31=32048 :=
    dense_square_append_digit (n:=15) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 255649)^62=132271 :=
    dense_square_append_digit (n:=31) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 255649)^124=22477 :=
    dense_square_append_digit (n:=62) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 255649)^249=106210 :=
    dense_square_append_digit (n:=124) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 255649)^499=103950 :=
    dense_square_append_digit (n:=249) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 255649)^998=86217 :=
    dense_square_append_digit (n:=499) (bit:=0) powEq8 (by decide +kernel)
  have powEq10 : (2:ZMod 255649)^1997=241530 :=
    dense_square_append_digit (n:=998) (bit:=1) powEq9 (by decide +kernel)
  have powEq11 : (2:ZMod 255649)^3994=195590 :=
    dense_square_append_digit (n:=1997) (bit:=0) powEq10 (by decide +kernel)
  have powEq : (2:ZMod 255649)^7989=7831 :=
    dense_square_append_digit (n:=3994) (bit:=1) powEq11 (by decide +kernel)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [powEq]
  exact orderOf_eq_prime_pow (p:=2) (n:=3) (x:=(7831:ZMod 255649))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem dense_order_witness_255649_5 : (5:ZMod 255649)^(2*7989)=1 := by
  have powWin0 : (5:ZMod 255649)^1=5 := by simp
  have powWin1 : (5:ZMod 255649)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) powWin0 (by decide +kernel)
  have powWin2 : (5:ZMod 255649)^7=78125 :=
    dense_square_append_digit (n:=3) (bit:=1) powWin1 (by decide +kernel)
  have powWin3 : (5:ZMod 255649)^15=245697 :=
    dense_square_append_digit (n:=7) (bit:=1) powWin2 (by decide +kernel)
  have powWin4 : (5:ZMod 255649)^31=19407 :=
    dense_square_append_digit (n:=15) (bit:=1) powWin3 (by decide +kernel)
  have powWin5 : (5:ZMod 255649)^62=60672 :=
    dense_square_append_digit (n:=31) (bit:=0) powWin4 (by decide +kernel)
  have powWin6 : (5:ZMod 255649)^124=1633 :=
    dense_square_append_digit (n:=62) (bit:=0) powWin5 (by decide +kernel)
  have powWin7 : (5:ZMod 255649)^249=39697 :=
    dense_square_append_digit (n:=124) (bit:=1) powWin6 (by decide +kernel)
  have powWin8 : (5:ZMod 255649)^499=156865 :=
    dense_square_append_digit (n:=249) (bit:=1) powWin7 (by decide +kernel)
  have powWin9 : (5:ZMod 255649)^998=156326 :=
    dense_square_append_digit (n:=499) (bit:=0) powWin8 (by decide +kernel)
  have powWin10 : (5:ZMod 255649)^1997=117936 :=
    dense_square_append_digit (n:=998) (bit:=1) powWin9 (by decide +kernel)
  have powWin11 : (5:ZMod 255649)^3994=60602 :=
    dense_square_append_digit (n:=1997) (bit:=0) powWin10 (by decide +kernel)
  have powWin12 : (5:ZMod 255649)^7989=255648 :=
    dense_square_append_digit (n:=3994) (bit:=1) powWin11 (by decide +kernel)
  have powWin : (5:ZMod 255649)^15978=1 :=
    dense_square_append_digit (n:=7989) (bit:=0) powWin12 (by decide +kernel)
  exact powWin

set_option maxRecDepth 12000 in
private theorem dense_order_witness_409033_2 : (2:ZMod 409033)^(1*51129)=1 := by
  have powWin0 : (2:ZMod 409033)^1=2 := by simp
  have powWin1 : (2:ZMod 409033)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powWin0 (by decide +kernel)
  have powWin2 : (2:ZMod 409033)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) powWin1 (by decide +kernel)
  have powWin3 : (2:ZMod 409033)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) powWin2 (by decide +kernel)
  have powWin4 : (2:ZMod 409033)^24=6863 :=
    dense_square_append_digit (n:=12) (bit:=0) powWin3 (by decide +kernel)
  have powWin5 : (2:ZMod 409033)^49=123948 :=
    dense_square_append_digit (n:=24) (bit:=1) powWin4 (by decide +kernel)
  have powWin6 : (2:ZMod 409033)^99=63481 :=
    dense_square_append_digit (n:=49) (bit:=1) powWin5 (by decide +kernel)
  have powWin7 : (2:ZMod 409033)^199=88490 :=
    dense_square_append_digit (n:=99) (bit:=1) powWin6 (by decide +kernel)
  have powWin8 : (2:ZMod 409033)^399=313729 :=
    dense_square_append_digit (n:=199) (bit:=1) powWin7 (by decide +kernel)
  have powWin9 : (2:ZMod 409033)^798=274651 :=
    dense_square_append_digit (n:=399) (bit:=0) powWin8 (by decide +kernel)
  have powWin10 : (2:ZMod 409033)^1597=248014 :=
    dense_square_append_digit (n:=798) (bit:=1) powWin9 (by decide +kernel)
  have powWin11 : (2:ZMod 409033)^3195=305246 :=
    dense_square_append_digit (n:=1597) (bit:=1) powWin10 (by decide +kernel)
  have powWin12 : (2:ZMod 409033)^6391=123661 :=
    dense_square_append_digit (n:=3195) (bit:=1) powWin11 (by decide +kernel)
  have powWin13 : (2:ZMod 409033)^12782=344216 :=
    dense_square_append_digit (n:=6391) (bit:=0) powWin12 (by decide +kernel)
  have powWin14 : (2:ZMod 409033)^25564=65546 :=
    dense_square_append_digit (n:=12782) (bit:=0) powWin13 (by decide +kernel)
  have powWin : (2:ZMod 409033)^51129=1 :=
    dense_square_append_digit (n:=25564) (bit:=1) powWin14 (by decide +kernel)
  exact powWin

set_option maxRecDepth 12000 in
private theorem dense_order_witness_409033_5 : orderOf ((5:ZMod 409033)^136344)=3 := by
  have powEq0 : (5:ZMod 409033)^1=5 := by simp
  have powEq1 : (5:ZMod 409033)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (5:ZMod 409033)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (5:ZMod 409033)^8=390625 :=
    dense_square_append_digit (n:=4) (bit:=0) powEq2 (by decide +kernel)
  have powEq4 : (5:ZMod 409033)^16=175140 :=
    dense_square_append_digit (n:=8) (bit:=0) powEq3 (by decide +kernel)
  have powEq5 : (5:ZMod 409033)^33=311419 :=
    dense_square_append_digit (n:=16) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (5:ZMod 409033)^66=69261 :=
    dense_square_append_digit (n:=33) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (5:ZMod 409033)^133=144518 :=
    dense_square_append_digit (n:=66) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (5:ZMod 409033)^266=227344 :=
    dense_square_append_digit (n:=133) (bit:=0) powEq7 (by decide +kernel)
  have powEq9 : (5:ZMod 409033)^532=293489 :=
    dense_square_append_digit (n:=266) (bit:=0) powEq8 (by decide +kernel)
  have powEq10 : (5:ZMod 409033)^1065=348278 :=
    dense_square_append_digit (n:=532) (bit:=1) powEq9 (by decide +kernel)
  have powEq11 : (5:ZMod 409033)^2130=56233 :=
    dense_square_append_digit (n:=1065) (bit:=0) powEq10 (by decide +kernel)
  have powEq12 : (5:ZMod 409033)^4260=325199 :=
    dense_square_append_digit (n:=2130) (bit:=0) powEq11 (by decide +kernel)
  have powEq13 : (5:ZMod 409033)^8521=263717 :=
    dense_square_append_digit (n:=4260) (bit:=1) powEq12 (by decide +kernel)
  have powEq14 : (5:ZMod 409033)^17043=10990 :=
    dense_square_append_digit (n:=8521) (bit:=1) powEq13 (by decide +kernel)
  have powEq15 : (5:ZMod 409033)^34086=115365 :=
    dense_square_append_digit (n:=17043) (bit:=0) powEq14 (by decide +kernel)
  have powEq16 : (5:ZMod 409033)^68172=376504 :=
    dense_square_append_digit (n:=34086) (bit:=0) powEq15 (by decide +kernel)
  have powEq : (5:ZMod 409033)^136344=376503 :=
    dense_square_append_digit (n:=68172) (bit:=0) powEq16 (by decide +kernel)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=3) (n:=0) (x:=(376503:ZMod 409033))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_511297_2 : orderOf ((2:ZMod 511297)^7989)=32 := by
  have powEq0 : (2:ZMod 511297)^1=2 := by simp
  have powEq1 : (2:ZMod 511297)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 511297)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 511297)^15=32768 :=
    dense_square_append_digit (n:=7) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 511297)^31=36248 :=
    dense_square_append_digit (n:=15) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 511297)^62=395511 :=
    dense_square_append_digit (n:=31) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 511297)^124=190456 :=
    dense_square_append_digit (n:=62) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 511297)^249=67136 :=
    dense_square_append_digit (n:=124) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 511297)^499=318882 :=
    dense_square_append_digit (n:=249) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 511297)^998=5158 :=
    dense_square_append_digit (n:=499) (bit:=0) powEq8 (by decide +kernel)
  have powEq10 : (2:ZMod 511297)^1997=35040 :=
    dense_square_append_digit (n:=998) (bit:=1) powEq9 (by decide +kernel)
  have powEq11 : (2:ZMod 511297)^3994=177503 :=
    dense_square_append_digit (n:=1997) (bit:=0) powEq10 (by decide +kernel)
  have powEq : (2:ZMod 511297)^7989=342550 :=
    dense_square_append_digit (n:=3994) (bit:=1) powEq11 (by decide +kernel)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [powEq]
  exact orderOf_eq_prime_pow (p:=2) (n:=4) (x:=(342550:ZMod 511297))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem dense_order_witness_511297_5 : orderOf ((5:ZMod 511297)^7989)=64 := by
  have powEq0 : (5:ZMod 511297)^1=5 := by simp
  have powEq1 : (5:ZMod 511297)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (5:ZMod 511297)^7=78125 :=
    dense_square_append_digit (n:=3) (bit:=1) powEq1 (by decide +kernel)
  have powEq3 : (5:ZMod 511297)^15=305383 :=
    dense_square_append_digit (n:=7) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (5:ZMod 511297)^31=222791 :=
    dense_square_append_digit (n:=15) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (5:ZMod 511297)^62=139515 :=
    dense_square_append_digit (n:=31) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (5:ZMod 511297)^124=381029 :=
    dense_square_append_digit (n:=62) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (5:ZMod 511297)^249=44564 :=
    dense_square_append_digit (n:=124) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (5:ZMod 511297)^499=362740 :=
    dense_square_append_digit (n:=249) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (5:ZMod 511297)^998=69838 :=
    dense_square_append_digit (n:=499) (bit:=0) powEq8 (by decide +kernel)
  have powEq10 : (5:ZMod 511297)^1997=420805 :=
    dense_square_append_digit (n:=998) (bit:=1) powEq9 (by decide +kernel)
  have powEq11 : (5:ZMod 511297)^3994=380609 :=
    dense_square_append_digit (n:=1997) (bit:=0) powEq10 (by decide +kernel)
  have powEq : (5:ZMod 511297)^7989=453077 :=
    dense_square_append_digit (n:=3994) (bit:=1) powEq11 (by decide +kernel)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [powEq]
  exact orderOf_eq_prime_pow (p:=2) (n:=5) (x:=(453077:ZMod 511297))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem dense_order_witness_524221_2 : orderOf ((2:ZMod 524221)^104844)=5 := by
  have powEq0 : (2:ZMod 524221)^1=2 := by simp
  have powEq1 : (2:ZMod 524221)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 524221)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 524221)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 524221)^25=4288 :=
    dense_square_append_digit (n:=12) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 524221)^51=78418 :=
    dense_square_append_digit (n:=25) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 524221)^102=270394 :=
    dense_square_append_digit (n:=51) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 524221)^204=336587 :=
    dense_square_append_digit (n:=102) (bit:=0) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 524221)^409=195413 :=
    dense_square_append_digit (n:=204) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 524221)^819=296311 :=
    dense_square_append_digit (n:=409) (bit:=1) powEq8 (by decide +kernel)
  have powEq10 : (2:ZMod 524221)^1638=6094 :=
    dense_square_append_digit (n:=819) (bit:=0) powEq9 (by decide +kernel)
  have powEq11 : (2:ZMod 524221)^3276=441366 :=
    dense_square_append_digit (n:=1638) (bit:=0) powEq10 (by decide +kernel)
  have powEq12 : (2:ZMod 524221)^6552=277030 :=
    dense_square_append_digit (n:=3276) (bit:=0) powEq11 (by decide +kernel)
  have powEq13 : (2:ZMod 524221)^13105=381442 :=
    dense_square_append_digit (n:=6552) (bit:=1) powEq12 (by decide +kernel)
  have powEq14 : (2:ZMod 524221)^26211=397407 :=
    dense_square_append_digit (n:=13105) (bit:=1) powEq13 (by decide +kernel)
  have powEq15 : (2:ZMod 524221)^52422=262979 :=
    dense_square_append_digit (n:=26211) (bit:=0) powEq14 (by decide +kernel)
  have powEq : (2:ZMod 524221)^104844=99016 :=
    dense_square_append_digit (n:=52422) (bit:=0) powEq15 (by decide +kernel)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=5) (n:=0) (x:=(99016:ZMod 524221))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_639637_2 : orderOf ((2:ZMod 639637)^4236)=151 := by
  have powEq0 : (2:ZMod 639637)^1=2 := by simp
  have powEq1 : (2:ZMod 639637)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 639637)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 639637)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 639637)^16=65536 :=
    dense_square_append_digit (n:=8) (bit:=0) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 639637)^33=249319 :=
    dense_square_append_digit (n:=16) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 639637)^66=40101 :=
    dense_square_append_digit (n:=33) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 639637)^132=42783 :=
    dense_square_append_digit (n:=66) (bit:=0) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 639637)^264=383632 :=
    dense_square_append_digit (n:=132) (bit:=0) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 639637)^529=147462 :=
    dense_square_append_digit (n:=264) (bit:=1) powEq8 (by decide +kernel)
  have powEq10 : (2:ZMod 639637)^1059=523621 :=
    dense_square_append_digit (n:=529) (bit:=1) powEq9 (by decide +kernel)
  have powEq11 : (2:ZMod 639637)^2118=470502 :=
    dense_square_append_digit (n:=1059) (bit:=0) powEq10 (by decide +kernel)
  have powEq : (2:ZMod 639637)^4236=162674 :=
    dense_square_append_digit (n:=2118) (bit:=0) powEq11 (by decide +kernel)
  have : Fact (Nat.Prime 151) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=151) (n:=0) (x:=(162674:ZMod 639637))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_639949_2 : orderOf ((2:ZMod 639949)^37644)=17 := by
  have powEq0 : (2:ZMod 639949)^1=2 := by simp
  have powEq1 : (2:ZMod 639949)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 639949)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 639949)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 639949)^18=262144 :=
    dense_square_append_digit (n:=9) (bit:=0) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 639949)^36=473218 :=
    dense_square_append_digit (n:=18) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 639949)^73=323551 :=
    dense_square_append_digit (n:=36) (bit:=1) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 639949)^147=304719 :=
    dense_square_append_digit (n:=73) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 639949)^294=268806 :=
    dense_square_append_digit (n:=147) (bit:=0) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 639949)^588=24046 :=
    dense_square_append_digit (n:=294) (bit:=0) powEq8 (by decide +kernel)
  have powEq10 : (2:ZMod 639949)^1176=336169 :=
    dense_square_append_digit (n:=588) (bit:=0) powEq9 (by decide +kernel)
  have powEq11 : (2:ZMod 639949)^2352=362702 :=
    dense_square_append_digit (n:=1176) (bit:=0) powEq10 (by decide +kernel)
  have powEq12 : (2:ZMod 639949)^4705=49493 :=
    dense_square_append_digit (n:=2352) (bit:=1) powEq11 (by decide +kernel)
  have powEq13 : (2:ZMod 639949)^9411=304503 :=
    dense_square_append_digit (n:=4705) (bit:=1) powEq12 (by decide +kernel)
  have powEq14 : (2:ZMod 639949)^18822=506348 :=
    dense_square_append_digit (n:=9411) (bit:=0) powEq13 (by decide +kernel)
  have powEq : (2:ZMod 639949)^37644=409642 :=
    dense_square_append_digit (n:=18822) (bit:=0) powEq14 (by decide +kernel)
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=17) (n:=0) (x:=(409642:ZMod 639949))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_819157_2 : orderOf ((2:ZMod 819157)^1068)=59 := by
  have powEq0 : (2:ZMod 819157)^1=2 := by simp
  have powEq1 : (2:ZMod 819157)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 819157)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 819157)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 819157)^16=65536 :=
    dense_square_append_digit (n:=8) (bit:=0) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 819157)^33=254290 :=
    dense_square_append_digit (n:=16) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 819157)^66=788834 :=
    dense_square_append_digit (n:=33) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 819157)^133=780350 :=
    dense_square_append_digit (n:=66) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 819157)^267=745366 :=
    dense_square_append_digit (n:=133) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 819157)^534=175102 :=
    dense_square_append_digit (n:=267) (bit:=0) powEq8 (by decide +kernel)
  have powEq : (2:ZMod 819157)^1068=483051 :=
    dense_square_append_digit (n:=534) (bit:=0) powEq9 (by decide +kernel)
  have : Fact (Nat.Prime 59) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=59) (n:=0) (x:=(483051:ZMod 819157))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 14000 in
theorem dense_far_seed_exclusions {a e : ℕ} (binary : a%36=18) (five : e%8=4)
    (seedTwo : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1)
    (seedFive : ∀ p, p.Prime → p≠2 → p∣1+5^e → p%24=1)
    (noA : ∀ d∈({5,7,13,17,19,23,59,151}:Finset ℕ), ¬d∣a)
    (noE : ∀ d∈({3}:Finset ℕ), ¬d∣e) :
    ∀ q∈denseFarExterior, q.Prime → ¬q∣2^a+1 ∧ ¬q∣1+5^e := by
  intro q hq qp
  simp only [denseFarExterior,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_81853_2 (by decide) (by decide) (noA 19 (by decide))
    · intro h
      exact (by decide : 81853%24≠1) (seedFive 81853 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(81919=5 ∨ 81919=41 ∨ 81919%12=1)) (seedTwo 81919 qp h)
    · intro h
      exact (by decide : 81919%24≠1) (seedFive 81919 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(102259=5 ∨ 102259=41 ∨ 102259%12=1)) (seedTwo 102259 qp h)
    · intro h
      exact (by decide : 102259%24≠1) (seedFive 102259 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_102397_2 (by decide) (by decide) (noA 23 (by decide))
    · intro h
      exact (by decide : 102397%24≠1) (seedFive 102397 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_127849_2 (by decide) (by decide) (noA 7 (by decide))
    · exact dense_no_seed_period (by decide) dense_order_witness_127849_5 (by omega) (by decide)
  · constructor
    · intro h
      exact (by decide : ¬(131071=5 ∨ 131071=41 ∨ 131071%12=1)) (seedTwo 131071 qp h)
    · intro h
      exact (by decide : 131071%24≠1) (seedFive 131071 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(159871=5 ∨ 159871=41 ∨ 159871%12=1)) (seedTwo 159871 qp h)
    · intro h
      exact (by decide : 159871%24≠1) (seedFive 159871 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(163819=5 ∨ 163819=41 ∨ 163819%12=1)) (seedTwo 163819 qp h)
    · intro h
      exact (by decide : 163819%24≠1) (seedFive 163819 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(199831=5 ∨ 199831=41 ∨ 199831%12=1)) (seedTwo 199831 qp h)
    · intro h
      exact (by decide : 199831%24≠1) (seedFive 199831 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(199999=5 ∨ 199999=41 ∨ 199999%12=1)) (seedTwo 199999 qp h)
    · intro h
      exact (by decide : 199999%24≠1) (seedFive 199999 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_204517_2 (by decide) (by decide) (noA 13 (by decide))
    · intro h
      exact (by decide : 204517%24≠1) (seedFive 204517 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_204793_2 (by decide) (by decide) (noA 7 (by decide))
    · exact dense_no_seed_odd_order dense_order_witness_204793_5 (by decide) (by decide) (noE 3 (by decide))
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_deep_order dense_order_witness_255649_2 (by omega)
    · exact dense_no_seed_period (by decide) dense_order_witness_255649_5 (by omega) (by decide)
  · constructor
    · intro h
      exact (by decide : ¬(255847=5 ∨ 255847=41 ∨ 255847%12=1)) (seedTwo 255847 qp h)
    · intro h
      exact (by decide : 255847%24≠1) (seedFive 255847 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(262111=5 ∨ 262111=41 ∨ 262111%12=1)) (seedTwo 262111 qp h)
    · intro h
      exact (by decide : 262111%24≠1) (seedFive 262111 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(319819=5 ∨ 319819=41 ∨ 319819%12=1)) (seedTwo 319819 qp h)
    · intro h
      exact (by decide : 319819%24≠1) (seedFive 319819 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(319831=5 ∨ 319831=41 ∨ 319831%12=1)) (seedTwo 319831 qp h)
    · intro h
      exact (by decide : 319831%24≠1) (seedFive 319831 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(327619=5 ∨ 327619=41 ∨ 327619%12=1)) (seedTwo 327619 qp h)
    · intro h
      exact (by decide : 327619%24≠1) (seedFive 327619 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_period (by decide) dense_order_witness_409033_2 (by omega) (by decide)
    · exact dense_no_seed_odd_order dense_order_witness_409033_5 (by decide) (by decide) (noE 3 (by decide))
  · constructor
    · intro h
      exact (by decide : ¬(409579=5 ∨ 409579=41 ∨ 409579%12=1)) (seedTwo 409579 qp h)
    · intro h
      exact (by decide : 409579%24≠1) (seedFive 409579 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_deep_order dense_order_witness_511297_2 (by omega)
    · exact dense_no_seed_deep_order dense_order_witness_511297_5 (by omega)
  · constructor
    · intro h
      exact (by decide : ¬(511579=5 ∨ 511579=41 ∨ 511579%12=1)) (seedTwo 511579 qp h)
    · intro h
      exact (by decide : 511579%24≠1) (seedFive 511579 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(511591=5 ∨ 511591=41 ∨ 511591%12=1)) (seedTwo 511591 qp h)
    · intro h
      exact (by decide : 511591%24≠1) (seedFive 511591 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(511711=5 ∨ 511711=41 ∨ 511711%12=1)) (seedTwo 511711 qp h)
    · intro h
      exact (by decide : 511711%24≠1) (seedFive 511711 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_524221_2 (by decide) (by decide) (noA 5 (by decide))
    · intro h
      exact (by decide : 524221%24≠1) (seedFive 524221 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(524287=5 ∨ 524287=41 ∨ 524287%12=1)) (seedTwo 524287 qp h)
    · intro h
      exact (by decide : 524287%24≠1) (seedFive 524287 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(639487=5 ∨ 639487=41 ∨ 639487%12=1)) (seedTwo 639487 qp h)
    · intro h
      exact (by decide : 639487%24≠1) (seedFive 639487 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_639637_2 (by decide) (by decide) (noA 151 (by decide))
    · intro h
      exact (by decide : 639637%24≠1) (seedFive 639637 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(639679=5 ∨ 639679=41 ∨ 639679%12=1)) (seedTwo 639679 qp h)
    · intro h
      exact (by decide : 639679%24≠1) (seedFive 639679 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_639949_2 (by decide) (by decide) (noA 17 (by decide))
    · intro h
      exact (by decide : 639949%24≠1) (seedFive 639949 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(655351=5 ∨ 655351=41 ∨ 655351%12=1)) (seedTwo 655351 qp h)
    · intro h
      exact (by decide : 655351%24≠1) (seedFive 655351 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(799999=5 ∨ 799999=41 ∨ 799999%12=1)) (seedTwo 799999 qp h)
    · intro h
      exact (by decide : 799999%24≠1) (seedFive 799999 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(818239=5 ∨ 818239=41 ∨ 818239%12=1)) (seedTwo 818239 qp h)
    · intro h
      exact (by decide : 818239%24≠1) (seedFive 818239 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_819157_2 (by decide) (by decide) (noA 59 (by decide))
    · intro h
      exact (by decide : 819157%24≠1) (seedFive 819157 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(999199=5 ∨ 999199=41 ∨ 999199%12=1)) (seedTwo 999199 qp h)
    · intro h
      exact (by decide : 999199%24≠1) (seedFive 999199 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(999499=5 ∨ 999499=41 ∨ 999499%12=1)) (seedTwo 999499 qp h)
    · intro h
      exact (by decide : 999499%24≠1) (seedFive 999499 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(999979=5 ∨ 999979=41 ∨ 999979%12=1)) (seedTwo 999979 qp h)
    · intro h
      exact (by decide : 999979%24≠1) (seedFive 999979 qp (by decide) h)

set_option maxRecDepth 14000 in
theorem dense_million_exterior_suppliers {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (seedTwo : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1)
    (seedFive : ∀ p, p.Prime → p≠2 → p∣1+5^e → p%24=1)
    (noFive : ¬5∣a)
    (oldA : ∀ d∈({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ), ¬d∣a)
    (oldE : ∀ d∈({5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}:Finset ℕ), e%(2*d)≠d) :
    ∀ q∈P, 623<q → q≤1000000 →
      ∃ p∈P, ∃ k : ℕ, p+1=q*k ∧ k%6=2 ∧
          (k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ) ∨ 1250≤k) := by
  intro q mem large small
  have qKnown := dense_exterior_million_prefix prime balance cutoff binary five q mem large small
  rcases Finset.mem_union.mp qKnown with known|far
  · exact dense_named_suppliers_from_ancestor prime balance cutoff binary five seedTwo seedFive
      noFive oldA oldE q known mem
  · have no151 := dense_binary_excludes_151 prime balance cutoff binary
    have no19 := dense_binary_exponent_sieve prime balance cutoff binary five seedTwo 19 (by decide)
    have noA : ∀ d∈({5,7,13,17,19,23,59,151}:Finset ℕ), ¬d∣a := by
      intro d hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact noFive
      · exact oldA 7 (by decide)
      · exact oldA 13 (by decide)
      · exact oldA 17 (by decide)
      · exact no19
      · exact oldA 23 (by decide)
      · exact oldA 59 (by decide)
      · exact no151
    have noThree : ¬3∣e := fun div =>
      oldE 12 (by decide) (dense_scaled_odd_level (k:=4) five (by decide) (by decide) (by decide) div)
    have noE : ∀ d∈({3}:Finset ℕ), ¬d∣e := by
      intro d hd
      rw [Finset.mem_singleton.mp hd]
      exact noThree
    obtain ⟨first,second⟩ := dense_far_seed_exclusions binary five seedTwo seedFive noA noE
      q far (prime q mem).1
    exact dense_exterior_supplier_of_seed_exclusion prime balance cutoff binary five mem large first second

end Erdos1052.DenseSmallSupport
