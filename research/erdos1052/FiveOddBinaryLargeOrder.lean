import research.erdos1052.FiveOddBinaryDivisorSieve
import research.erdos1052.FiveOddFour29179IntermediateSuppliers

/-! The first seed-compatible binary order in the early 29179 chain forces a larger prime. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private abbrev seedIndex : ℕ := 1788990850063
private abbrev firstSeed : ℕ := 10733945100379

private theorem prime_26454187 : Nat.Prime 26454187 := by
  apply lucas_primality _ (3:ZMod 26454187) (by reduce_mod_char)
  intro q qp div
  let factors : List ℕ := [2, 3, 3, 11, 23, 37, 157]
  have primes : ∀ r∈factors, r.Prime := by decide +kernel
  have mem := mem_list_primes_of_dvd_prod qp.prime (fun r hr => (primes r hr).prime)
    (show q∣factors.prod from div)
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime_binary_seed_index_1788990850063 : Nat.Prime 1788990850063 := by
  apply lucas_primality _ (7:ZMod seedIndex) (by reduce_mod_char)
  intro q qp div
  let factors : List ℕ := [2, 3, 3, 13, 17, 17, 26454187]
  have primes : ∀ r∈factors, r.Prime := by
    intro r mem
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime_26454187 | decide
  have mem := mem_list_primes_of_dvd_prod qp.prime (fun r hr => (primes r hr).prime)
    (show q∣factors.prod from div)
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem binary_seed_index_factor {p : ℕ} (hp : p.Prime) (noTwo : p≠2) (noThree : p≠3)
    (divides : p∣2^seedIndex+1) : 2*seedIndex∣p-1 := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  have twoNonzero : (2:ZMod p)≠0 := by
    intro zero
    have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast zero)
    exact noTwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp div)
  have zero := (ZMod.natCast_eq_zero_iff (2^seedIndex+1) p).mpr divides
  push_cast at zero
  have negative : (2:ZMod p)^seedIndex= -1 := eq_neg_of_add_eq_zero_left zero
  have double : (2:ZMod p)^(seedIndex*2)=1 := by rw [pow_mul, negative]; norm_num
  have period := orderOf_dvd_iff_pow_eq_one.mpr double
  have indexDvd : seedIndex∣orderOf (2:ZMod p) := by
    by_contra! absent
    have cop := prime_binary_seed_index_1788990850063.coprime_iff_not_dvd.mpr absent
    have twoPeriod := orderOf_dvd_iff_pow_eq_one.mp (cop.symm.dvd_of_dvd_mul_left period)
    have threeDvd : p∣3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by linear_combination twoPeriod)
    exact noThree ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp threeDvd)
  exact (show Nat.Coprime 2 seedIndex by decide).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (hp.even_sub_one noTwo))
    (indexDvd.trans (ZMod.orderOf_dvd_card_sub_one twoNonzero))

private theorem binary_seed_has_another_factor {n : ℕ} (large : 3*firstSeed<n)
    (factor : 3*firstSeed∣n) (noTwo : ¬2∣n) (noFive : ¬5∣n)
    (noNine : ¬9∣n) (noSquare : ¬firstSeed^2∣n) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠5 ∧ p≠firstSeed ∧ p∣n := by
  obtain ⟨z, product⟩ := factor
  have zLarge : 1<z := by
    by_contra! small
    have upper := Nat.mul_le_mul_left (3*firstSeed) small
    rw [←product, mul_one] at upper
    exact (not_le_of_gt large) upper
  let p := z.minFac
  have hp : p.Prime := Nat.minFac_prime zLarge.ne'
  have pz : p∣z := Nat.minFac_dvd z
  have pTerm : p∣n := by
    rw [product]
    exact pz.mul_left (3*firstSeed)
  have excludes {d b : ℕ} (hd : ¬b∣n) (mul : b∣(3*firstSeed)*d) : p≠d := by
    intro eq
    subst d
    apply hd
    rw [product]
    exact mul.trans (Nat.mul_dvd_mul_left _ pz)
  exact ⟨p, hp, fun eq => noTwo (eq ▸ pTerm), excludes (d:=3) (b:=9) noNine (by decide),
    fun eq => noFive (eq ▸ pTerm),
    excludes (d:=firstSeed) (b:=firstSeed^2) noSquare (by decide), pTerm⟩

private theorem pow_add_one_dvd_iff (n q : ℕ) : q∣2^n+1 ↔ (2:ZMod q)^n+1=0 := by
  rw [←ZMod.natCast_eq_zero_iff (2^n+1) q]
  push_cast
  rfl

private theorem seed_term_bound {m : ℕ} (large : 50 ≤ m) : 3 * firstSeed < 2^m + 1 := by
  have first : 3 * firstSeed < (2:ℕ)^50 := by decide
  have powers : (2:ℕ)^50 ≤ 2^m := Nat.pow_le_pow_right (by decide) large
  exact first.trans_le (powers.trans (Nat.le_add_right _ _))

private theorem binary_seed_index_has_another_factor :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠5 ∧ p≠firstSeed ∧ p∣2^seedIndex+1 := by
  refine binary_seed_has_another_factor (seed_term_bound (by decide : 50 ≤ seedIndex))
    ((pow_add_one_dvd_iff seedIndex (3*firstSeed)).mpr (by reduce_mod_char)) ?_ ?_ ?_ ?_
  · intro d
    have impossible := (pow_add_one_dvd_iff seedIndex 2).mp d
    reduce_mod_char at impossible
    exact (by decide : (1:ZMod 2)≠0) impossible
  · intro d
    have impossible := (pow_add_one_dvd_iff seedIndex 5).mp d
    reduce_mod_char at impossible
    exact (by decide : (4:ZMod 5)≠0) impossible
  · intro d
    have impossible := (pow_add_one_dvd_iff seedIndex 9).mp d
    reduce_mod_char at impossible
    exact (by decide : (3:ZMod 9)≠0) impossible
  · intro d
    have impossible := (pow_add_one_dvd_iff seedIndex (firstSeed^2)).mp d
    reduce_mod_char at impossible
    exact (by decide : (113458224048511719877440563:ZMod (firstSeed^2))≠0) impossible

theorem five_odd_binary_seed_index_forces_prime {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (multiple : 1788990850063∣a) :
    ∃ p∈P, 42935780401513≤p := by
  obtain ⟨p, hp, p2, p3, p5, other, divides⟩ := binary_seed_index_has_another_factor
  obtain ⟨k, shift⟩ := binary_seed_index_factor hp p2 p3 divides
  have formula : p=2*seedIndex*k+1 := (Nat.sub_add_cancel hp.one_lt.le).symm.trans
    (congrArg (·+1) shift)
  have lifted : p∣2^a+1 := by
    obtain ⟨t, rfl⟩ := multiple
    have tOdd : Odd t := by
      refine Nat.odd_iff.mpr ?_
      have parity := Nat.odd_iff.mp odd
      simpa only [Nat.mul_mod, show seedIndex%2=1 by decide, one_mul, Nat.mod_mod] using parity
    have zero := (ZMod.natCast_eq_zero_iff (2^seedIndex+1) p).mpr divides
    push_cast at zero
    have neg : (2:ZMod p)^seedIndex= -1 := eq_neg_of_add_eq_zero_left zero
    apply (ZMod.natCast_eq_zero_iff (2^(seedIndex*t)+1) p).mp
    push_cast
    rw [pow_mul, neg, tOdd.neg_one_pow, neg_add_cancel]
  obtain ⟨_, binarySeed, _, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have present := binarySeed p hp p2 (by simpa using p5) lifted
  refine ⟨p, present, ?_⟩
  have mod3 : p%3=1 := by
    have forbidZero : p%3≠0 := fun h => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
    have forbidTwo := no2mod3 p present
    omega
  have mod8 : p%8=1 ∨ p%8=3 := by
    have notLast : ¬(p%8=5 ∨ p%8=7) := fun h =>
      odd_binary_blocked_by_mod_eight hp (lt_of_le_of_ne hp.two_le p2.symm) odd h lifted
    have parity := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
    omega
  by_contra! small
  have kSmall : k<12 := by
    apply lt_of_not_ge
    intro larger
    have lower : 2*seedIndex*12+1≤2*seedIndex*k+1 :=
      Nat.succ_le_succ (Nat.mul_le_mul_left (2*seedIndex) larger)
    rw [←formula] at lower
    exact (not_le_of_gt small) lower
  have checked : ∀ s : Fin 12, (2*seedIndex*s.val+1)%3=1 →
      ((2*seedIndex*s.val+1)%8=1 ∨ (2*seedIndex*s.val+1)%8=3) → s.val=0 ∨ s.val=3 := by
    decide +kernel
  rw [formula] at mod3 mod8
  rcases checked ⟨k,kSmall⟩ mod3 mod8 with zero | first
  · exact hp.ne_one (by rw [formula, show k=0 from zero]; decide)
  · exact other (by rw [formula, show k=3 from first]; decide)


theorem five_odd_binary_seed_blocks_10733945100379 {a : ℕ} (absent : ¬1788990850063∣a) :
    ¬10733945100379∣2^a+1 := by
  exact no_seed_of_odd_prime_in_order (b:=2) (m:=2)
    prime_binary_seed_index_1788990850063 (by decide) absent
    (by reduce_mod_char) (by reduce_mod_char; decide)

end Erdos1052.ForcedCore
