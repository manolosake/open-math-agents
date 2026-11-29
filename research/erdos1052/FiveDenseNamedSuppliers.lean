import research.erdos1052.FiveDenseExteriorSuppliers

/-! Seed obstructions for the small exterior support primes. -/

namespace Erdos1052.DenseSmallSupport

def denseNamedExterior : Finset ℕ := {1249,1279,1999,2557,4999,5113,5119,8191,12799,15991,16381,20479,24979,25579,31249,31981,39979,40903,40927,49957,49999,51157,51199,62497,63949,79999}

private theorem dense_no_seed_period {p b a k u : ℕ} (odd : Odd u)
    (period : (b:ZMod p)^(k*u)=1) (dvd : k∣a) (different : (1:ZMod p)≠ -1) : ¬p∣1+b^a := by
  intro seed
  have cast := (ZMod.natCast_eq_zero_iff (1+b^a) p).mpr seed
  push_cast at cast
  have neg : (b:ZMod p)^a = -1 := by linear_combination cast
  obtain ⟨x,hx⟩ := dvd
  have pow : ((b:ZMod p)^a)^u=1 := calc
    _ = (b:ZMod p)^((k*u)*x) := by
      rw [←pow_mul,hx]
      exact congrArg (fun n : ℕ => (b:ZMod p)^n) (by ring)
    _ = 1 := by rw [pow_mul,period,one_pow]
  rw [neg,odd.neg_one_pow] at pow
  exact different pow.symm

private theorem dense_no_seed_odd_order {p b a k t : ℕ}
    (order : orderOf ((b:ZMod p)^k)=t) (prime : t.Prime)
    (notTwo : ¬t∣2) (excluded : ¬t∣a) : ¬p∣1+b^a := by
  intro seed
  have divided := dense_order_divides_twice (k:=k) seed
  rw [order] at divided
  exact excluded ((prime.dvd_mul.mp divided).resolve_left notTwo)

private theorem dense_no_seed_deep_order {p b a k t : ℕ}
    (order : orderOf ((b:ZMod p)^k)=t) (excluded : ¬t∣2*a) : ¬p∣1+b^a := by
  intro seed
  have divided := dense_order_divides_twice (k:=k) seed
  rw [order] at divided
  exact excluded divided

set_option maxRecDepth 12000 in
private theorem dense_order_witness_1249_2 : orderOf ((2:ZMod 1249)^12)=13 := by
  have powEq0 : (2:ZMod 1249)^1=2 := by simp
  have powEq1 : (2:ZMod 1249)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 1249)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) powEq1 (by decide +kernel)
  have powEq : (2:ZMod 1249)^12=349 :=
    dense_square_append_digit (n:=6) (bit:=0) powEq2 (by decide +kernel)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=13) (n:=0) (x:=(349:ZMod 1249))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_1249_5 : orderOf ((5:ZMod 1249)^39)=16 := by
  have powEq0 : (5:ZMod 1249)^1=5 := by simp
  have powEq1 : (5:ZMod 1249)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (5:ZMod 1249)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (5:ZMod 1249)^9=938 :=
    dense_square_append_digit (n:=4) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (5:ZMod 1249)^19=242 :=
    dense_square_append_digit (n:=9) (bit:=1) powEq3 (by decide +kernel)
  have powEq : (5:ZMod 1249)^39=554 :=
    dense_square_append_digit (n:=19) (bit:=1) powEq4 (by decide +kernel)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [powEq]
  exact orderOf_eq_prime_pow (p:=2) (n:=3) (x:=(554:ZMod 1249))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem dense_order_witness_2557_2 : orderOf ((2:ZMod 2557)^36)=71 := by
  have powEq0 : (2:ZMod 2557)^1=2 := by simp
  have powEq1 : (2:ZMod 2557)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 2557)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 2557)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 2557)^18=1330 :=
    dense_square_append_digit (n:=9) (bit:=0) powEq3 (by decide +kernel)
  have powEq : (2:ZMod 2557)^36=2013 :=
    dense_square_append_digit (n:=18) (bit:=0) powEq4 (by decide +kernel)
  have : Fact (Nat.Prime 71) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=71) (n:=0) (x:=(2013:ZMod 2557))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_5113_2 : (2:ZMod 5113)^(2*213)=1 := by
  have powWin0 : (2:ZMod 5113)^1=2 := by simp
  have powWin1 : (2:ZMod 5113)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powWin0 (by decide +kernel)
  have powWin2 : (2:ZMod 5113)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) powWin1 (by decide +kernel)
  have powWin3 : (2:ZMod 5113)^13=3079 :=
    dense_square_append_digit (n:=6) (bit:=1) powWin2 (by decide +kernel)
  have powWin4 : (2:ZMod 5113)^26=739 :=
    dense_square_append_digit (n:=13) (bit:=0) powWin3 (by decide +kernel)
  have powWin5 : (2:ZMod 5113)^53=3173 :=
    dense_square_append_digit (n:=26) (bit:=1) powWin4 (by decide +kernel)
  have powWin6 : (2:ZMod 5113)^106=432 :=
    dense_square_append_digit (n:=53) (bit:=0) powWin5 (by decide +kernel)
  have powWin7 : (2:ZMod 5113)^213=5112 :=
    dense_square_append_digit (n:=106) (bit:=1) powWin6 (by decide +kernel)
  have powWin : (2:ZMod 5113)^426=1 :=
    dense_square_append_digit (n:=213) (bit:=0) powWin7 (by decide +kernel)
  exact powWin

set_option maxRecDepth 12000 in
private theorem dense_order_witness_5113_5 : orderOf ((5:ZMod 5113)^568)=3 := by
  have powEq0 : (5:ZMod 5113)^1=5 := by simp
  have powEq1 : (5:ZMod 5113)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (5:ZMod 5113)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (5:ZMod 5113)^8=2037 :=
    dense_square_append_digit (n:=4) (bit:=0) powEq2 (by decide +kernel)
  have powEq4 : (5:ZMod 5113)^17=3404 :=
    dense_square_append_digit (n:=8) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (5:ZMod 5113)^35=677 :=
    dense_square_append_digit (n:=17) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (5:ZMod 5113)^71=1021 :=
    dense_square_append_digit (n:=35) (bit:=1) powEq5 (by decide +kernel)
  have powEq7 : (5:ZMod 5113)^142=4502 :=
    dense_square_append_digit (n:=71) (bit:=0) powEq6 (by decide +kernel)
  have powEq8 : (5:ZMod 5113)^284=72 :=
    dense_square_append_digit (n:=142) (bit:=0) powEq7 (by decide +kernel)
  have powEq : (5:ZMod 5113)^568=71 :=
    dense_square_append_digit (n:=284) (bit:=0) powEq8 (by decide +kernel)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=3) (n:=0) (x:=(71:ZMod 5113))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_16381_2 : orderOf ((2:ZMod 16381)^3276)=5 := by
  have powEq0 : (2:ZMod 16381)^1=2 := by simp
  have powEq1 : (2:ZMod 16381)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 16381)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 16381)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 16381)^25=6144 :=
    dense_square_append_digit (n:=12) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 16381)^51=13824 :=
    dense_square_append_digit (n:=25) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 16381)^102=2230 :=
    dense_square_append_digit (n:=51) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 16381)^204=9457 :=
    dense_square_append_digit (n:=102) (bit:=0) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 16381)^409=5559 :=
    dense_square_append_digit (n:=204) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 16381)^819=15830 :=
    dense_square_append_digit (n:=409) (bit:=1) powEq8 (by decide +kernel)
  have powEq10 : (2:ZMod 16381)^1638=8743 :=
    dense_square_append_digit (n:=819) (bit:=0) powEq9 (by decide +kernel)
  have powEq : (2:ZMod 16381)^3276=6303 :=
    dense_square_append_digit (n:=1638) (bit:=0) powEq10 (by decide +kernel)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=5) (n:=0) (x:=(6303:ZMod 16381))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_31249_2 : orderOf ((2:ZMod 31249)^124)=7 := by
  have powEq0 : (2:ZMod 31249)^1=2 := by simp
  have powEq1 : (2:ZMod 31249)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 31249)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 31249)^15=1519 :=
    dense_square_append_digit (n:=7) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 31249)^31=21119 :=
    dense_square_append_digit (n:=15) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 31249)^62=26433 :=
    dense_square_append_digit (n:=31) (bit:=0) powEq4 (by decide +kernel)
  have powEq : (2:ZMod 31249)^124=7098 :=
    dense_square_append_digit (n:=62) (bit:=0) powEq5 (by decide +kernel)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=7) (n:=0) (x:=(7098:ZMod 31249))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_31249_5 : orderOf ((5:ZMod 31249)^248)=7 := by
  have powEq0 : (5:ZMod 31249)^1=5 := by simp
  have powEq1 : (5:ZMod 31249)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (5:ZMod 31249)^7=15627 :=
    dense_square_append_digit (n:=3) (bit:=1) powEq1 (by decide +kernel)
  have powEq3 : (5:ZMod 31249)^15=23468 :=
    dense_square_append_digit (n:=7) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (5:ZMod 31249)^31=10742 :=
    dense_square_append_digit (n:=15) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (5:ZMod 31249)^62=19256 :=
    dense_square_append_digit (n:=31) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (5:ZMod 31249)^124=24151 :=
    dense_square_append_digit (n:=62) (bit:=0) powEq5 (by decide +kernel)
  have powEq : (5:ZMod 31249)^248=8216 :=
    dense_square_append_digit (n:=124) (bit:=0) powEq6 (by decide +kernel)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=7) (n:=0) (x:=(8216:ZMod 31249))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_31981_2 : orderOf ((2:ZMod 31981)^492)=13 := by
  have powEq0 : (2:ZMod 31981)^1=2 := by simp
  have powEq1 : (2:ZMod 31981)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 31981)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 31981)^15=787 :=
    dense_square_append_digit (n:=7) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 31981)^30=11730 :=
    dense_square_append_digit (n:=15) (bit:=0) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 31981)^61=21276 :=
    dense_square_append_digit (n:=30) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 31981)^123=18204 :=
    dense_square_append_digit (n:=61) (bit:=1) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 31981)^246=30475 :=
    dense_square_append_digit (n:=123) (bit:=0) powEq6 (by decide +kernel)
  have powEq : (2:ZMod 31981)^492=29366 :=
    dense_square_append_digit (n:=246) (bit:=0) powEq7 (by decide +kernel)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=13) (n:=0) (x:=(29366:ZMod 31981))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_49957_2 : orderOf ((2:ZMod 49957)^724)=23 := by
  have powEq0 : (2:ZMod 49957)^1=2 := by simp
  have powEq1 : (2:ZMod 49957)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 49957)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 49957)^11=2048 :=
    dense_square_append_digit (n:=5) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 49957)^22=47873 :=
    dense_square_append_digit (n:=11) (bit:=0) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 49957)^45=43551 :=
    dense_square_append_digit (n:=22) (bit:=1) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 49957)^90=22139 :=
    dense_square_append_digit (n:=45) (bit:=0) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 49957)^181=14388 :=
    dense_square_append_digit (n:=90) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 49957)^362=42693 :=
    dense_square_append_digit (n:=181) (bit:=0) powEq7 (by decide +kernel)
  have powEq : (2:ZMod 49957)^724=11104 :=
    dense_square_append_digit (n:=362) (bit:=0) powEq8 (by decide +kernel)
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=23) (n:=0) (x:=(11104:ZMod 49957))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_51157_2 : orderOf ((2:ZMod 51157)^1044)=7 := by
  have powEq0 : (2:ZMod 51157)^1=2 := by simp
  have powEq1 : (2:ZMod 51157)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 51157)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 51157)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 51157)^16=14379 :=
    dense_square_append_digit (n:=8) (bit:=0) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 51157)^32=30204 :=
    dense_square_append_digit (n:=16) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 51157)^65=48827 :=
    dense_square_append_digit (n:=32) (bit:=1) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 51157)^130=6258 :=
    dense_square_append_digit (n:=65) (bit:=0) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 51157)^261=3761 :=
    dense_square_append_digit (n:=130) (bit:=1) powEq7 (by decide +kernel)
  have powEq9 : (2:ZMod 51157)^522=25789 :=
    dense_square_append_digit (n:=261) (bit:=0) powEq8 (by decide +kernel)
  have powEq : (2:ZMod 51157)^1044=31521 :=
    dense_square_append_digit (n:=522) (bit:=0) powEq9 (by decide +kernel)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=7) (n:=0) (x:=(31521:ZMod 51157))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 12000 in
private theorem dense_order_witness_62497_2 : (2:ZMod 62497)^(1*217)=1 := by
  have powWin0 : (2:ZMod 62497)^1=2 := by simp
  have powWin1 : (2:ZMod 62497)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powWin0 (by decide +kernel)
  have powWin2 : (2:ZMod 62497)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) powWin1 (by decide +kernel)
  have powWin3 : (2:ZMod 62497)^13=8192 :=
    dense_square_append_digit (n:=6) (bit:=1) powWin2 (by decide +kernel)
  have powWin4 : (2:ZMod 62497)^27=36669 :=
    dense_square_append_digit (n:=13) (bit:=1) powWin3 (by decide +kernel)
  have powWin5 : (2:ZMod 62497)^54=55103 :=
    dense_square_append_digit (n:=27) (bit:=0) powWin4 (by decide +kernel)
  have powWin6 : (2:ZMod 62497)^108=48858 :=
    dense_square_append_digit (n:=54) (bit:=0) powWin5 (by decide +kernel)
  have powWin : (2:ZMod 62497)^217=1 :=
    dense_square_append_digit (n:=108) (bit:=1) powWin6 (by decide +kernel)
  exact powWin

set_option maxRecDepth 12000 in
private theorem dense_order_witness_62497_5 : orderOf ((5:ZMod 62497)^279)=32 := by
  have powEq0 : (5:ZMod 62497)^1=5 := by simp
  have powEq1 : (5:ZMod 62497)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) powEq0 (by decide +kernel)
  have powEq2 : (5:ZMod 62497)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (5:ZMod 62497)^8=15643 :=
    dense_square_append_digit (n:=4) (bit:=0) powEq2 (by decide +kernel)
  have powEq4 : (5:ZMod 62497)^17=13476 :=
    dense_square_append_digit (n:=8) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (5:ZMod 62497)^34=48791 :=
    dense_square_append_digit (n:=17) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (5:ZMod 62497)^69=4767 :=
    dense_square_append_digit (n:=34) (bit:=1) powEq5 (by decide +kernel)
  have powEq7 : (5:ZMod 62497)^139=1899 :=
    dense_square_append_digit (n:=69) (bit:=1) powEq6 (by decide +kernel)
  have powEq : (5:ZMod 62497)^279=31869 :=
    dense_square_append_digit (n:=139) (bit:=1) powEq7 (by decide +kernel)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [powEq]
  exact orderOf_eq_prime_pow (p:=2) (n:=4) (x:=(31869:ZMod 62497))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
private theorem dense_order_witness_63949_2 : orderOf ((2:ZMod 63949)^876)=73 := by
  have powEq0 : (2:ZMod 63949)^1=2 := by simp
  have powEq1 : (2:ZMod 63949)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) powEq0 (by decide +kernel)
  have powEq2 : (2:ZMod 63949)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) powEq1 (by decide +kernel)
  have powEq3 : (2:ZMod 63949)^13=8192 :=
    dense_square_append_digit (n:=6) (bit:=1) powEq2 (by decide +kernel)
  have powEq4 : (2:ZMod 63949)^27=52726 :=
    dense_square_append_digit (n:=13) (bit:=1) powEq3 (by decide +kernel)
  have powEq5 : (2:ZMod 63949)^54=40148 :=
    dense_square_append_digit (n:=27) (bit:=0) powEq4 (by decide +kernel)
  have powEq6 : (2:ZMod 63949)^109=54718 :=
    dense_square_append_digit (n:=54) (bit:=1) powEq5 (by decide +kernel)
  have powEq7 : (2:ZMod 63949)^219=62586 :=
    dense_square_append_digit (n:=109) (bit:=1) powEq6 (by decide +kernel)
  have powEq8 : (2:ZMod 63949)^438=3248 :=
    dense_square_append_digit (n:=219) (bit:=0) powEq7 (by decide +kernel)
  have powEq : (2:ZMod 63949)^876=61868 :=
    dense_square_append_digit (n:=438) (bit:=0) powEq8 (by decide +kernel)
  have : Fact (Nat.Prime 73) := ⟨by decide⟩
  rw [powEq]
  simpa using (orderOf_eq_prime_pow (p:=73) (n:=0) (x:=(61868:ZMod 63949))
    (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 14000 in
theorem dense_named_seed_exclusions {a e : ℕ} (binary : a%36=18) (five : e%8=4)
    (seedTwo : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1)
    (seedFive : ∀ p, p.Prime → p≠2 → p∣1+5^e → p%24=1)
    (noA : ∀ d∈({5,7,13,23,71,73}:Finset ℕ), ¬d∣a)
    (noE : ∀ d∈({3,7}:Finset ℕ), ¬d∣e) :
    ∀ q∈denseNamedExterior, q.Prime → ¬q∣2^a+1 ∧ ¬q∣1+5^e := by
  intro q hq qp
  simp only [denseNamedExterior,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_1249_2 (by decide) (by decide) (noA 13 (by decide))
    · exact dense_no_seed_deep_order dense_order_witness_1249_5 (by omega)
  · constructor
    · intro h
      exact (by decide : ¬(1279=5 ∨ 1279=41 ∨ 1279%12=1)) (seedTwo 1279 qp h)
    · intro h
      exact (by decide : 1279%24≠1) (seedFive 1279 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(1999=5 ∨ 1999=41 ∨ 1999%12=1)) (seedTwo 1999 qp h)
    · intro h
      exact (by decide : 1999%24≠1) (seedFive 1999 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_2557_2 (by decide) (by decide) (noA 71 (by decide))
    · intro h
      exact (by decide : 2557%24≠1) (seedFive 2557 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(4999=5 ∨ 4999=41 ∨ 4999%12=1)) (seedTwo 4999 qp h)
    · intro h
      exact (by decide : 4999%24≠1) (seedFive 4999 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_period (by decide) dense_order_witness_5113_2 (by omega) (by decide)
    · exact dense_no_seed_odd_order dense_order_witness_5113_5 (by decide) (by decide) (noE 3 (by decide))
  · constructor
    · intro h
      exact (by decide : ¬(5119=5 ∨ 5119=41 ∨ 5119%12=1)) (seedTwo 5119 qp h)
    · intro h
      exact (by decide : 5119%24≠1) (seedFive 5119 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(8191=5 ∨ 8191=41 ∨ 8191%12=1)) (seedTwo 8191 qp h)
    · intro h
      exact (by decide : 8191%24≠1) (seedFive 8191 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(12799=5 ∨ 12799=41 ∨ 12799%12=1)) (seedTwo 12799 qp h)
    · intro h
      exact (by decide : 12799%24≠1) (seedFive 12799 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(15991=5 ∨ 15991=41 ∨ 15991%12=1)) (seedTwo 15991 qp h)
    · intro h
      exact (by decide : 15991%24≠1) (seedFive 15991 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_16381_2 (by decide) (by decide) (noA 5 (by decide))
    · intro h
      exact (by decide : 16381%24≠1) (seedFive 16381 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(20479=5 ∨ 20479=41 ∨ 20479%12=1)) (seedTwo 20479 qp h)
    · intro h
      exact (by decide : 20479%24≠1) (seedFive 20479 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(24979=5 ∨ 24979=41 ∨ 24979%12=1)) (seedTwo 24979 qp h)
    · intro h
      exact (by decide : 24979%24≠1) (seedFive 24979 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(25579=5 ∨ 25579=41 ∨ 25579%12=1)) (seedTwo 25579 qp h)
    · intro h
      exact (by decide : 25579%24≠1) (seedFive 25579 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_31249_2 (by decide) (by decide) (noA 7 (by decide))
    · exact dense_no_seed_odd_order dense_order_witness_31249_5 (by decide) (by decide) (noE 7 (by decide))
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_31981_2 (by decide) (by decide) (noA 13 (by decide))
    · intro h
      exact (by decide : 31981%24≠1) (seedFive 31981 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(39979=5 ∨ 39979=41 ∨ 39979%12=1)) (seedTwo 39979 qp h)
    · intro h
      exact (by decide : 39979%24≠1) (seedFive 39979 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(40903=5 ∨ 40903=41 ∨ 40903%12=1)) (seedTwo 40903 qp h)
    · intro h
      exact (by decide : 40903%24≠1) (seedFive 40903 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(40927=5 ∨ 40927=41 ∨ 40927%12=1)) (seedTwo 40927 qp h)
    · intro h
      exact (by decide : 40927%24≠1) (seedFive 40927 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_49957_2 (by decide) (by decide) (noA 23 (by decide))
    · intro h
      exact (by decide : 49957%24≠1) (seedFive 49957 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(49999=5 ∨ 49999=41 ∨ 49999%12=1)) (seedTwo 49999 qp h)
    · intro h
      exact (by decide : 49999%24≠1) (seedFive 49999 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_51157_2 (by decide) (by decide) (noA 7 (by decide))
    · intro h
      exact (by decide : 51157%24≠1) (seedFive 51157 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(51199=5 ∨ 51199=41 ∨ 51199%12=1)) (seedTwo 51199 qp h)
    · intro h
      exact (by decide : 51199%24≠1) (seedFive 51199 qp (by decide) h)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_period (by decide) dense_order_witness_62497_2 (by omega) (by decide)
    · exact dense_no_seed_deep_order dense_order_witness_62497_5 (by omega)
  · constructor
    · rw [show 2^a+1=1+2^a by omega]
      exact dense_no_seed_odd_order dense_order_witness_63949_2 (by decide) (by decide) (noA 73 (by decide))
    · intro h
      exact (by decide : 63949%24≠1) (seedFive 63949 qp (by decide) h)
  · constructor
    · intro h
      exact (by decide : ¬(79999=5 ∨ 79999=41 ∨ 79999%12=1)) (seedTwo 79999 qp h)
    · intro h
      exact (by decide : 79999%24≠1) (seedFive 79999 qp (by decide) h)

theorem dense_named_exterior_suppliers {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (seedTwo : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1)
    (seedFive : ∀ p, p.Prime → p≠2 → p∣1+5^e → p%24=1)
    (noA : ∀ d∈({5,7,13,23,71,73}:Finset ℕ), ¬d∣a)
    (noE : ∀ d∈({3,7}:Finset ℕ), ¬d∣e) :
    ∀ q∈denseNamedExterior, q∈P →
      ∃ p∈P, ∃ k : ℕ, p+1=q*k ∧ k%6=2 ∧
        (k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ) ∨ 1250≤k) := by
  intro q hq mem
  have bounds : ∀ q∈denseNamedExterior, 623<q := by decide +kernel
  obtain ⟨two,fivePower⟩ := dense_named_seed_exclusions binary five seedTwo seedFive noA noE
    q hq (prime q mem).1
  exact dense_exterior_supplier_of_seed_exclusion prime balance cutoff binary five mem
    (bounds q hq) two fivePower


theorem dense_named_suppliers_from_ancestor {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (seedTwo : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1)
    (seedFive : ∀ p, p.Prime → p≠2 → p∣1+5^e → p%24=1)
    (noFive : ¬5∣a)
    (oldA : ∀ d∈({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ), ¬d∣a)
    (oldE : ∀ d∈({5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}:Finset ℕ), e%(2*d)≠d) :
    ∀ q∈denseNamedExterior, q∈P →
      ∃ p∈P, ∃ k : ℕ, p+1=q*k ∧ k%6=2 ∧
        (k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ) ∨ 1250≤k) := by
  apply dense_named_exterior_suppliers prime balance cutoff binary five seedTwo seedFive
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl|other
    · exact noFive
    · have subset : ({7,13,23,71,73}:Finset ℕ) ⊆
          ({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ) := by
        decide +kernel
      exact oldA d (subset other)
  · intro d hd div
    have data : ∀ d∈({3,7}:Finset ℕ), Nat.Coprime 4 d ∧ Odd d ∧
        4*d∈({5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}:Finset ℕ) := by
      decide +kernel
    obtain ⟨coprime,odd,md⟩ := data d hd
    exact (oldE (4*d) md) (dense_scaled_odd_level five (by decide) coprime odd div)

end Erdos1052.DenseSmallSupport
