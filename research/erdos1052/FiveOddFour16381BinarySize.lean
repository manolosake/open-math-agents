import research.erdos1052.FiveOddFour16381RequiredPrimes
import research.erdos1052.FiveOddFour5839BinarySize

/-! The binary exponent is at least 139 in the 5839 branch. -/

namespace Erdos1052.ForcedCore

def oddFour16381SmallSupport : Finset ℕ := oddFour5839SmallSupport ∪
  {15991,9739,19477,12703,12799,16381,20479,31249}

set_option maxRecDepth 16000 in
theorem five_odd_four_5839_binary_exponent_at_least_139 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (a14 : a%14≠7) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p) : 139≤a := by
  have old := five_odd_four_5839_small_support_subset prime balance ares no2mod3 minimum emin
    four core no313 p997 p5839 source127 source997
  have p15991 := (five_odd_four_997_supplies_1999_by_15991_after_5839 prime balance ares no2mod3
    minimum emin four core no313 p997 p5839 source127 source997).1
  have p9739 := five_odd_four_997_forces_9739_after_5839 prime balance ares no2mod3 minimum emin
    four core no313 p997 p5839 source127 source997
  have p19477 := (five_odd_four_997_supplies_9739_by_19477_after_5839 prime balance ares no2mod3
    minimum emin four core no313 p997 p5839 source127 source997).1
  have additional := (five_odd_four_19477_required_primes prime balance ares no2mod3 minimum emin
    four e3 core no313 p997 p5839 source127 source997).1
  have last := five_odd_four_16381_required_primes prime balance ares no2mod3 minimum emin
    four e3 core no313 p997 p5839 source127 source997
  have subset : oddFour16381SmallSupport⊆P := by
    intro p hp
    rcases Finset.mem_union.mp hp with prev|more
    · exact old prev
    · simp only [Finset.mem_insert,Finset.mem_singleton] at more
      rcases more with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact p15991
      · exact p9739
      · exact p19477
      · exact additional (by decide)
      · exact additional (by decide)
      · exact additional (by decide)
      · exact last (by decide)
      · exact last (by decide)
  have lower : (∑ p∈oddFour16381SmallSupport, (p+1).factorization 2) ≤ ∑ p∈P, (p+1).factorization 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
  have count : (∑ p∈oddFour16381SmallSupport, (p+1).factorization 2)=130 := by decide +kernel
  have full := five_binary_exponent_sum (by omega : 0<a) prime balance
  rw [count,full] at lower
  by_contra! short
  have exactExponent : a=133 := by omega
  exact a14 (by rw [exactExponent])

end Erdos1052.ForcedCore
