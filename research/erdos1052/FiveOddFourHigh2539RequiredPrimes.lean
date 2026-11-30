import research.erdos1052.FiveOddFourHigh2539Missing4999
import research.erdos1052.FiveOddFourHigh2539Missing5119
import research.erdos1052.FiveOddFourHigh2539Missing8191
import research.erdos1052.FiveOddFourHigh1459Certificate
import research.erdos1052.FiveOddFour5839BinarySize

/-! Additional required primes and the binary exponent in the large-supplier branch above 2539. -/

namespace Erdos1052.ForcedCore

theorem five_odd_four_high2539_required_primes {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p) : ({4999,5119,8191}:Finset ℕ)⊆P := by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · exact five_odd_four_997_forces_4999_with_large_2539_supplier prime balance odd no2mod3
      minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
  · exact five_odd_four_997_forces_5119_with_large_2539_supplier prime balance odd no2mod3
      minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
  · exact five_odd_four_997_forces_8191_with_large_2539_supplier prime balance odd no2mod3
      minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539

def oddFourHigh2539SmallSupport : Finset ℕ := oddFourCore ∪
  {397,487,823,997,1249,1279,1459,1999,2557,2539,4999,5119,8191}

set_option maxRecDepth 16000 in
theorem five_odd_four_high2539_small_support_subset_of_odd {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p) : oddFourHigh2539SmallSupport⊆P := by
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := by
    obtain ⟨r,hr,k,shift,_,lo⟩ := source997
    exact ⟨r,hr,⟨k,shift⟩,lo⟩
  have source73 : ∃ p∈P,73∣p+1 ∧ 1459≤p := ⟨1459,p1459,by decide,le_rfl⟩
  have fourSources := five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin
    four core no313 p997 source997'
  have p1249 := five_odd_four_997_forces_1249 prime balance odd no2mod3 minimum emin four core
    no313 p997 source73 source127 source997
  have p1999 := five_odd_four_997_forces_1999_with_large_1459_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459
  have p2557 := five_odd_four_997_forces_2557_with_large_1459_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459
  have p2539 := five_odd_four_997_forces_2539_with_large_2557_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
  have more := five_odd_four_high2539_required_primes prime balance odd no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
  intro p hp
  rcases Finset.mem_union.mp hp with prev|additional
  · exact core prev
  · simp only [Finset.mem_insert,Finset.mem_singleton] at additional
    rcases additional with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (fourSources 397 (by decide)).1
    · exact (fourSources 487 (by decide)).1
    · exact (fourSources 823 (by decide)).1
    · exact p997
    · exact p1249
    · exact (fourSources 1279 (by decide)).1
    · exact p1459
    · exact p1999
    · exact p2557
    · exact p2539
    · exact more (by decide)
    · exact more (by decide)
    · exact more (by decide)

set_option maxRecDepth 16000 in
theorem five_odd_four_high2539_small_support_subset {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p) : oddFourHigh2539SmallSupport⊆P := by
  exact five_odd_four_high2539_small_support_subset_of_odd prime balance
    (Nat.odd_iff.mpr (by omega)) no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539

set_option maxRecDepth 16000 in
theorem five_odd_four_high2539_binary_exponent_at_least_97 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (a14 : a%14≠7) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p) : 97≤a := by
  have subset := five_odd_four_high2539_small_support_subset prime balance ares no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
  have lower : (∑ p∈oddFourHigh2539SmallSupport, (p+1).factorization 2) ≤ ∑ p∈P, (p+1).factorization 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
  have count : (∑ p∈oddFourHigh2539SmallSupport, (p+1).factorization 2)=89 := by decide +kernel
  have full := five_binary_exponent_sum (by omega : 0<a) prime balance
  rw [count,full] at lower
  by_contra! short
  have exactExponent : a=91 := by omega
  exact a14 (by rw [exactExponent])

end Erdos1052.ForcedCore
