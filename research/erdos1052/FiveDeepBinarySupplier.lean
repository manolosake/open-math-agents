import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# The unique supplier of 3 in the deep binary branch

The exponent sieve forces divisibility by 2^20. Every odd prime in the
binary seed then has an element of order 2^21. One seed prime is 2 modulo
3, belongs to the support, and is the unique simple supplier of 3.
The order argument specializes @futurum-dev's proof in PR 50885.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem double_divisor {d e : ℕ} (pos : 0<d) (div : d ∣ e)
    (exclude : e%(2*d)≠d) : 2*d ∣ e := by
  obtain ⟨k,rfl⟩ := div
  rcases Nat.even_or_odd k with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact ⟨i,by ring⟩
  · exfalso
    apply exclude
    rw [show d*(2*i+1)=d+2*d*i by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : d<2*d)]

theorem five_binary_sieve_divisor {a : ℕ} (four : 4 ∣ a)
    (sieve : ∀ r : ℕ, 2≤r → r<20 → a % 2^(r+1) ≠ 2^r) : 2^20 ∣ a := by
  have step (j : ℕ) (top : j+2≤20) : 2^(j+2) ∣ a := by
    induction j with
    | zero => exact four
    | succ j ih =>
      have prev := ih (by omega)
      have exc := sieve (j+2) (by omega) (by omega)
      have eq : 2^(j+2+1)=2*2^(j+2) := by rw [pow_succ,mul_comm]
      rw [eq] at exc
      simpa only [Nat.succ_eq_add_one,show j+1+2=j+2+1 by omega,eq] using
        double_divisor (by positivity : 0<2^(j+2)) prev exc
  exact step 18 (by decide)

theorem five_binary_order_divisor {q a v : ℕ} (prime : q.Prime) (odd : q≠2)
    (factor : q ∣ 2^a+1) (div : 2^v ∣ a) : 2^(v+1) ∣ q-1 := by
  have : Fact q.Prime := ⟨prime⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have neg_one_ne : (-1:ZMod q) ≠ 1 := by
    intro eq
    have zero : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -eq
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp zero))
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr factor
  push_cast at zero
  obtain ⟨m,hm⟩ := div
  have hx : ((2:ZMod q)^m)^(2^v) = -1 := by
    rw [← pow_mul,mul_comm,←hm]
    linear_combination zero
  have hx0 : (2:ZMod q)^m ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by norm_num))] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have h1 : ¬ ((2:ZMod q)^m)^(2^v)=1 := by rw [hx]; exact neg_one_ne
  have h2 : ((2:ZMod q)^m)^(2^(v+1))=1 := by rw [pow_succ,pow_mul,hx]; norm_num
  rw [← orderOf_eq_prime_pow h1 h2]
  exact ZMod.orderOf_dvd_card_sub_one hx0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem deep_supplier_size {q : ℕ} (qp : q.Prime) (qm : q%3=2)
    (not9 : ¬9 ∣ q+1) (power : 2097152 ∣ q-1) : 104857601≤q := by
  obtain ⟨t,ht⟩ := power
  have qpos := qp.pos
  have repr : q=2097152*t+1 := by omega
  by_contra! small
  have lt : t<50 := by omega
  let divisors : List ℕ := [5,11,97,37,7,647,17,107,6011,13]
  have cert : ∀ i : Fin 50, (2097152*i.val+1)%3=2 → ¬9 ∣ (2097152*i.val+1)+1 →
      divisors.any (fun d => decide (1<d ∧ d<2097152*i.val+1 ∧ d ∣ 2097152*i.val+1)) = true := by
    decide +kernel
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (cert ⟨t,lt⟩ (repr ▸ qm) (repr ▸ not9))
  obtain ⟨d1,less,dv⟩ := of_decide_eq_true hd
  change d<2097152*t+1 at less
  change d∣2097152*t+1 at dv
  rw [←repr] at less dv
  rcases (Nat.dvd_prime qp).mp dv with one | eq <;> omega

theorem five_deep_binary_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (pos : 0<a) (four : 4 ∣ a)
    (sieve : ∀ r : ℕ, 2≤r → r<20 → a % 2^(r+1) ≠ 2^r) :
    ∃ q ∈ P, q.Prime ∧ q ∣ 2^a+1 ∧ q%3=2 ∧ 2^21 ∣ q-1 ∧
      104857601≤q ∧ ∀ p ∈ P, 3 ∣ p+1 → p=q := by
  obtain ⟨k,hk⟩ := four
  have pow3 := (show 2^4 ≡ 1 [MOD 3] by decide).pow k
  have pow5 := (show 2^4 ≡ 1 [MOD 5] by decide).pow k
  rw [←pow_mul,←hk,one_pow] at pow3 pow5
  change 2^a%3=1 at pow3
  change 2^a%5=1 at pow5
  obtain ⟨q,qp,qd,qm⟩ := exists_prime_mod3 (2^a+1) (by omega)
  have q2 : q ≠ 2 := by
    rintro rfl
    have d := dvd_pow_self 2 pos.ne'
    have one := (Nat.dvd_add_right d).mp qd
    omega
  have q5 : q ∉ ({5}:Finset ℕ) := by
    intro mem
    obtain rfl := Finset.mem_singleton.mp mem
    omega
  obtain ⟨_,seed,unique,_,_,square,_,_⟩ := facts prime (hK5 e) balance
  have hq := seed q qp q2 q5 qd
  have not9 := square 3 (by decide) (by decide) (by decide) q hq
  have power := five_binary_order_divisor qp q2 qd (five_binary_sieve_divisor ⟨k,hk⟩ sieve)
  refine ⟨q,hq,qp,qd,qm,power,?_,fun p hp div =>
    unique 3 (by decide) (by decide) (by decide) p hp q hq div (by omega)⟩
  exact deep_supplier_size qp qm not9 power

end Erdos1052.ForcedCore
