import research.erdos1052.FiveDenseBinarySieve

/-! A lower bound on the binary exponent in the dense support case. -/

namespace Erdos1052.DenseSmallSupport

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem dense_balance_factorization {a e c : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (absent : c ∉ P) :
    (2^a+1).factorization c + (1+5^e).factorization c +
      ∑ p ∈ P, (p+1).factorization c =
    (2^(a+1)).factorization c + (5^e).factorization c := by
  have raw := congrArg (fun n : ℕ => n.factorization c) balance
  have sp : ∀ p ∈ P, (p+1) ≠ 0 := fun p _ => by omega
  have pp : ∀ p ∈ P, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
  have zs : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr sp
  have zp : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr pp
  have lhs₁ : 2^a+1 ≠ 0 := by positivity
  have lhs₂ : 1+5^e ≠ 0 := by positivity
  have rhs₁ : (2:ℕ)^(a+1) ≠ 0 := by positivity
  have rhs₂ : (5:ℕ)^e ≠ 0 := by positivity
  simp only [Nat.factorization_mul (mul_ne_zero lhs₁ lhs₂) zs, Nat.factorization_mul lhs₁ lhs₂,
    Nat.factorization_mul (mul_ne_zero rhs₁ rhs₂) zp, Nat.factorization_mul rhs₁ rhs₂,
    Finsupp.add_apply, Nat.factorization_prod_apply sp, Nat.factorization_prod_apply pp] at raw
  have zero : ∑ p ∈ P, p.factorization c = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have ne : p≠c := fun eq => absent (eq ▸ hp)
    simp [(prime p hp).1.factorization,ne]
  simpa only [zero,add_zero] using raw


private theorem dense_not_27 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) : ¬27∣a := by
  intro div
  have src : 279073∣2^a+1 := by
    have carry := (by decide +kernel : 279073∣1+2^54).trans
      (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=54) (show a%108=54 by omega))
    simpa only [Nat.add_comm 1 (2^a)] using carry
  obtain ⟨close,fromTwo,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have first := fromTwo 279073 (by norm_num) (by decide) (by decide) src
  have second := close 139537 (by norm_num) (by decide) (by decide) 279073 first (by decide)
  have thirteen := (cutoff 13 (by decide)).mpr (by decide)
  have same := unique 7 (by decide) (by decide) (by decide) 139537 second 13 thirteen (by decide) (by decide)
  omega

set_option maxRecDepth 14000 in
private theorem dense_not_a18 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (emin : 41≤e) : a≠18 := by
  intro eq
  subst a
  have noTwo : 2∉P := fun h => (prime 2 h).2 rfl
  have fiveOne : (1+5^e).factorization 2=1 := by
    have powEq := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
    rw [one_pow] at powEq
    change 5^e%4=1 at powEq
    have le1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+5^e≠0)).mp
      (show 2^1∣1+5^e by change 2∣1+5^e; omega)
    have ge1 := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+5^e≠0) (k:=2)).mpr
      (show ¬2^2∣1+5^e by change ¬4∣1+5^e; omega)
    omega
  have b2 := dense_balance_factorization prime balance noTwo
  rw [show (2^18+1:ℕ).factorization 2=0 by decide +kernel,fiveOne,Nat.prime_two.factorization_pow,
    Nat.prime_five.factorization_pow] at b2
  simp only [Finsupp.single_apply,show (5:ℕ)≠2 by decide,if_false,if_true,zero_add,add_zero] at b2
  have count : (∑ p ∈ P, (p+1).factorization 2)=18 := by omega
  have dlo : denseCore⊆P := by
    intro p hp
    exact (cutoff p ((by decide : ∀ p∈denseCore, p≤623) p hp)).mpr hp
  let U := P \ denseCore
  have sumDense : (∑ p ∈ denseCore, (p+1).factorization 2)=18 := by decide +kernel
  have split : (∑ p ∈ U, (p+1).factorization 2)+(∑ p ∈ denseCore, (p+1).factorization 2) =
      ∑ p ∈ P, (p+1).factorization 2 := Finset.sum_sdiff dlo
  have sumU : (∑ p ∈ U, (p+1).factorization 2)=0 := by omega
  have exactSupport : P=denseCore := by
    refine Finset.Subset.antisymm ?_ dlo
    intro p hp
    by_contra h
    have mem : p∈U := Finset.mem_sdiff.mpr ⟨hp,h⟩
    have term := Finset.single_le_sum (fun q _ => Nat.zero_le ((q+1).factorization 2)) mem
    have odd := Nat.odd_iff.mp ((prime p hp).1.odd_of_ne_two (prime p hp).2)
    have positive := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show 2^1∣p+1 by change 2∣p+1; omega)
    omega
  rw [exactSupport] at balance
  rw [show (∏ p ∈ denseCore, (p+1))=1783783981056000 by decide +kernel,
    show (∏ p ∈ denseCore, p)=893322425454459 by decide +kernel] at balance
  have ge : 5^5≤(5:ℕ)^e := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at balance ge
  omega


private theorem dense_binary_chain_block {a e d p q c : ℕ} {P : Finset ℕ}
    (prime : ∀ r∈P, r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r ∈ P, (r+1)) = 2^(a+1)*5^e*(∏ r ∈ P, r))
    (h11 : 11∈P) (binary : a%36=18) (coprime : Nat.Coprime 18 d) (odd : Odd d)
    (witness : p∣1+2^(18*d))
    (pp : p.Prime) (p2 : p≠2) (p5 : p∉({5}:Finset ℕ))
    (qp : q.Prime) (q2 : q≠2) (q5 : q∉({5}:Finset ℕ)) (pq : q∣p+1)
    (cp : c.Prime) (c2 : c≠2) (c5 : c∉({5}:Finset ℕ)) (qc : c∣q+1)
    (bad : c%3=2) (not11 : c≠11) : ¬d∣a := by
  intro dDiv
  have fromSeed : p∣2^a+1 := by
    have carried := witness.trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=18*d)
      (dense_scaled_odd_level binary (by decide) coprime odd dDiv))
    simpa only [Nat.add_comm 1 (2^a)] using carried
  obtain ⟨close,fromTwo,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have hp := fromTwo p pp p2 p5 fromSeed
  have hq := close q qp q2 q5 p hp pq
  have hc := close c cp c2 c5 q hq qc
  exact not11 (unique 3 (by decide) (by decide) (by decide) c hc 11 h11 (by omega) (by decide))

set_option maxRecDepth 10000 in
private theorem dense_two_137 : 4933∣1+2^(18*137) := by
  have h0 : (2:ZMod 4933)^1=2 := by simp
  have h1 : (2:ZMod 4933)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 4933)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 4933)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 4933)^19=1390 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 4933)^38=3297 :=
    dense_square_append_digit (n:=19) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 4933)^77=687 :=
    dense_square_append_digit (n:=38) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 4933)^154=3334 :=
    dense_square_append_digit (n:=77) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 4933)^308=1507 :=
    dense_square_append_digit (n:=154) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 4933)^616=1869 :=
    dense_square_append_digit (n:=308) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 4933)^1233=1194 :=
    dense_square_append_digit (n:=616) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 4933)^2466=4932 :=
    dense_square_append_digit (n:=1233) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*137)) 4933).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 4933)+2^2466=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem dense_two_151 : 5437∣1+2^(18*151) := by
  have h0 : (2:ZMod 5437)^1=2 := by simp
  have h1 : (2:ZMod 5437)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 5437)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 5437)^10=1024 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 5437)^21=3907 :=
    dense_square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 5437)^42=2990 :=
    dense_square_append_digit (n:=21) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 5437)^84=1672 :=
    dense_square_append_digit (n:=42) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 5437)^169=1932 :=
    dense_square_append_digit (n:=84) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 5437)^339=247 :=
    dense_square_append_digit (n:=169) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 5437)^679=2404 :=
    dense_square_append_digit (n:=339) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 5437)^1359=4807 :=
    dense_square_append_digit (n:=679) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 5437)^2718=5436 :=
    dense_square_append_digit (n:=1359) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*151)) 5437).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 5437)+2^2718=0
  rw [h11]
  decide +kernel

theorem dense_binary_excludes_151 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) : ¬151∣a :=
  dense_binary_chain_block (d:=151) (p:=5437) (q:=2719) (c:=17)
    prime balance ((cutoff 11 (by decide)).mpr (by decide)) binary (by decide) (by decide) dense_two_151
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 16000 in
theorem dense_binary_exponent_large {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (seedResidue : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1)
    (oldSieve : ∀ d∈({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ), ¬d∣a) (noFive : ¬5∣a) (emin : 41≤e) :
    4626≤a := by
  have no27 := dense_not_27 prime balance cutoff binary
  have no18 := dense_not_a18 prime balance cutoff emin
  have sieve := dense_binary_exponent_sieve prime balance cutoff binary five seedResidue
  have h11 := (cutoff 11 (by decide)).mpr (by decide)
  have no137 := dense_binary_chain_block (d:=137) (p:=4933) (q:=2467) (c:=617)
    prime balance h11 binary (by decide) (by decide) dense_two_137
    (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have no151 := dense_binary_excludes_151 prime balance cutoff binary
  have repr : a=18*(a/18) := by omega
  have mOdd : (a/18)%2=1 := by omega
  obtain ⟨d,dp,div⟩ := Nat.exists_prime_and_dvd (show a/18≠1 by omega)
  have lift : d∣a := repr ▸ dvd_mul_of_dvd_right div 18
  have table : ∀ d : Fin 257, d.val.Prime →
      d.val=2 ∨ d.val=3 ∨ d.val=5 ∨ d.val=137 ∨ d.val=151 ∨ d.val∈({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ) ∨ d.val∈({11,19,29,53,83,89,113,131,149,157,167,173,179,197,211,227,229,233,239,241,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,373,379,383,389,397,401,409,419,421,431,433,439,449,457,461,463,467,479,487,491,499}:Finset ℕ) := by
    decide +kernel
  have lower : 257≤d := by
    by_contra! less
    rcases table ⟨d,less⟩ dp with rfl|rfl|rfl|rfl|rfl|prev|fresh
    · omega
    · exact no27 (by omega)
    · exact noFive lift
    · exact no137 lift
    · exact no151 lift
    · exact oldSieve d prev lift
    · exact sieve d fresh lift
  have reach := Nat.le_of_dvd (by omega : 0<a/18) div
  omega

end Erdos1052.DenseSmallSupport
