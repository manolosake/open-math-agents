import research.erdos1052.FiveOddFourDeepChainSmall9739RequiredPrimes
import research.erdos1052.FiveOddFourDeepChainHigh19477Missing20479
import research.erdos1052.FiveOddFourDeepChainHigh19477Missing31249

/-! The binary exponent when 19477 has a large simple supplier. -/

namespace Erdos1052.ForcedCore

def oddFourDeepChainHigh19477Support : Finset ℕ := oddFourSmall9739AfterLarge8191Support ∪ {20479,31249}

set_option maxRecDepth 16000 in
theorem five_odd_four_high19477_binary_exponent_at_least_127 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (divisors : ∀ d, d∣a → d%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p) : 127≤a := by
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  have a3 : ¬3∣a := by omega
  have subset := five_odd_four_small9739_after_large_8191_support_subset prime balance ares no2mod3 minimum emin
    four e3 core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  have p20479 := five_odd_four_997_forces_20479_with_large_supplier_of_19477 prime balance odd a3 no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477
  have p31249 := five_odd_four_997_forces_31249_with_large_supplier_of_19477 prime balance odd a3 no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477
  have required : oddFourDeepChainHigh19477Support⊆P := by
    intro p hp
    rcases Finset.mem_union.mp hp with old|additional
    · exact subset old
    · simp only [Finset.mem_insert,Finset.mem_singleton] at additional
      rcases additional with rfl|rfl
      · exact p20479
      · exact p31249
  have lower : (∑ p∈oddFourDeepChainHigh19477Support, (p+1).factorization 2) ≤
      ∑ p∈P, (p+1).factorization 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg required (fun _ _ _ => Nat.zero_le _)
  have count : (∑ p∈oddFourDeepChainHigh19477Support, (p+1).factorization 2)=119 := by decide +kernel
  have full := five_binary_exponent_sum (by omega : 0<a) prime balance
  rw [count,full] at lower
  by_contra! short
  have exactExponent : a=121 := by omega
  have factor : 11∣a := exactExponent.symm ▸ (by decide : (11:ℕ)∣121)
  exact (by decide : ¬(11:ℕ)%6=1) (divisors 11 factor)

end Erdos1052.ForcedCore
