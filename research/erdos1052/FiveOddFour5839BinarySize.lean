import research.erdos1052.FiveOddFour5839RequiredPrimes
import research.erdos1052.FiveOddDeepSupportParity

/-! An exact lower bound on the binary exponent in the 5839 branch. -/

namespace Erdos1052.ForcedCore

theorem five_binary_exponent_sum {a e : ℕ} {P : Finset ℕ} (apos : 0<a)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p)) :
    (∑ p∈P,(p+1).factorization 2)=a := by
  have raw := congrArg (fun n : ℕ => n.factorization 2) balance
  have sp : ∀ p ∈ P, (p+1)≠0 := fun p _ => by omega
  have pp : ∀ p ∈ P, p≠0 := fun p hp => (prime p hp).1.ne_zero
  have zs : (∏ p ∈ P, (p+1))≠0 := Finset.prod_ne_zero_iff.mpr sp
  have zp : (∏ p ∈ P, p)≠0 := Finset.prod_ne_zero_iff.mpr pp
  have lhs₁ : 2^a+1≠0 := by positivity
  have lhs₂ : 1+5^e≠0 := by positivity
  have rhs₁ : (2:ℕ)^(a+1)≠0 := by positivity
  have rhs₂ : (5:ℕ)^e≠0 := by positivity
  simp only [Nat.factorization_mul (mul_ne_zero lhs₁ lhs₂) zs, Nat.factorization_mul lhs₁ lhs₂,
    Nat.factorization_mul (mul_ne_zero rhs₁ rhs₂) zp, Nat.factorization_mul rhs₁ rhs₂,
    Finsupp.add_apply, Nat.factorization_prod_apply sp, Nat.factorization_prod_apply pp] at raw
  have zero : (∑ p∈P,p.factorization 2)=0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp [(prime p hp).1.factorization,(prime p hp).2]
  have binaryZero : (2^a+1).factorization 2=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k,hk⟩ : (2:ℕ)∣2^a := dvd_pow_self 2 (by omega)
    rw [hk]
    omega
  have fiveOne : (1+5^e).factorization 2=1 := by
    have m := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
    rw [one_pow] at m
    change 5^e%4=1 at m
    have atLeast := (Nat.prime_two.pow_dvd_iff_le_factorization lhs₂).mp
      (show 2^1∣1+5^e by change 2∣1+5^e; omega)
    have atMost := mt (Nat.prime_two.pow_dvd_iff_le_factorization lhs₂ (k:=2)).mpr
      (show ¬2^2∣1+5^e by change ¬4∣1+5^e; omega)
    omega
  rw [binaryZero,fiveOne,Nat.prime_two.factorization_pow,Nat.prime_five.factorization_pow,zero] at raw
  simp only [Finsupp.single_apply,show (5:ℕ)≠2 by decide,if_false,if_true,zero_add,add_zero] at raw
  omega

theorem five_odd_four_core_binary_exponent_at_least_37 {a e : ℕ} {P : Finset ℕ}
    (apos : 0<a) (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (core : oddFourCore⊆P) : 37≤a := by
  have lower : (∑ p∈oddFourCore, (p+1).factorization 2) ≤ ∑ p∈P, (p+1).factorization 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg core (fun _ _ _ => Nat.zero_le _)
  have count : (∑ p∈oddFourCore, (p+1).factorization 2)=37 := by decide +kernel
  rw [count,five_binary_exponent_sum apos prime balance] at lower
  exact lower

def oddFour5839SmallSupport : Finset ℕ := oddFourCore ∪
  {397,487,823,997,1249,1279,5839,11677,24979,1999,2539,2557,4999,5077,5113,5119,8191}

set_option maxRecDepth 16000 in
theorem five_odd_four_5839_small_support_subset {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p) : oddFour5839SmallSupport⊆P := by
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  have source73 : ∃ p∈P,73∣p+1 ∧ 1459≤p := ⟨5839,p5839,by decide,by decide⟩
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := by
    obtain ⟨p,hp,k,shift,_,lo⟩ := source997
    exact ⟨p,hp,⟨k,shift⟩,lo⟩
  have forced := five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin
    four core no313 p997 source997'
  have p1249 := five_odd_four_997_forces_1249 prime balance odd no2mod3 minimum emin four core
    no313 p997 source73 source127 source997
  obtain ⟨s,hs,ds,ls⟩ := five_odd_four_1249_needs_supplier prime balance odd no2mod3 four core p1249
  have eqs := five_odd_four_997_supplies_1249_by_24979_after_5839 prime balance odd no2mod3
    minimum emin four core no313 p997 p5839 source127 source997 hs ds ls
  have p24979 : 24979∈P := eqs ▸ hs
  obtain ⟨p11677,_,_,_,_⟩ := five_odd_four_997_forces_11677_after_5839 prime balance
    odd no2mod3 minimum emin fourDvd core no313 p997 p5839 source997'
  have more := five_odd_four_5839_required_primes prime balance odd no2mod3
    minimum emin four core no313 p997 p5839 source127 source997
  intro p hp
  rcases Finset.mem_union.mp hp with h|h
  · exact core h
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (forced 397 (by decide)).1
    · exact (forced 487 (by decide)).1
    · exact (forced 823 (by decide)).1
    · exact p997
    · exact p1249
    · exact (forced 1279 (by decide)).1
    · exact p5839
    · exact p11677
    · exact p24979
    · exact more (by decide)
    · exact more (by decide)
    · exact more (by decide)
    · exact more (by decide)
    · exact more (by decide)
    · exact more (by decide)
    · exact more (by decide)
    · exact more (by decide)

set_option maxRecDepth 16000 in
theorem five_odd_four_5839_binary_exponent_at_least_103 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p) : 103≤a := by
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  have even : Even e := ⟨e/2,by omega⟩
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := by
    obtain ⟨p,hp,k,shift,_,lo⟩ := source997
    exact ⟨p,hp,⟨k,shift⟩,lo⟩
  obtain ⟨_,t,ht,_,lt⟩ := five_odd_four_997_forces_11677_after_5839 prime balance
    odd no2mod3 minimum emin fourDvd core no313 p997 p5839 source997'
  have subset := five_odd_four_5839_small_support_subset prime balance ares no2mod3
    minimum emin four core no313 p997 p5839 source127 source997
  let U := P \ oddFour5839SmallSupport
  have mem : t∈U := Finset.mem_sdiff.mpr ⟨ht,fun m => by
    have small : t≤24979 := (by decide +kernel : ∀ p∈oddFour5839SmallSupport,p≤24979) t m
    omega⟩
  have nonempty : 0<U.card := Finset.card_pos.mpr ⟨t,mem⟩
  have cardSmall : oddFour5839SmallSupport.card=32 := by decide +kernel
  have cardAdd : U.card+oddFour5839SmallSupport.card=P.card := Finset.card_sdiff_add_card_eq_card subset
  have parity := five_odd_deep_support_even ares even (core (by decide))
    (fun p hp => (prime p hp).1) no2mod3 balance
  obtain ⟨m,hm⟩ := parity
  have twoMore : 2≤U.card := by omega
  have unit (p : ℕ) (hp : p∈U) : 1≤(p+1).factorization 2 := by
    have po := Nat.odd_iff.mp ((prime p (Finset.mem_sdiff.mp hp).1).1.odd_of_ne_two
      (prime p (Finset.mem_sdiff.mp hp).1).2)
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  have sumU : U.card≤∑ p∈U,(p+1).factorization 2 := by
    simpa using (Finset.sum_le_sum (fun p hp => unit p hp) :
      (∑ _ ∈ U, (1:ℕ))≤∑ p∈U,(p+1).factorization 2)
  have smallSum : (∑ p∈oddFour5839SmallSupport,(p+1).factorization 2)=96 := by decide +kernel
  have full := five_binary_exponent_sum (by omega : 0<a) prime balance
  have split : (∑ p∈U,(p+1).factorization 2)+(∑ p∈oddFour5839SmallSupport,(p+1).factorization 2)=
      ∑ p∈P,(p+1).factorization 2 := Finset.sum_sdiff subset
  omega

end Erdos1052.ForcedCore
