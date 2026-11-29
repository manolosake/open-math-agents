import research.erdos1052.FiveOddDeepUnseededPrimes

/-! Seed exclusions for four primes in the four-modulo-eight branch. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 16000 in
theorem five_odd_four_four_candidates_unseeded {a e p : ℕ}
    (odd : Odd a) (multiple : 4∣e) (mem : p∈({397,487,823,1279}:Finset ℕ)) :
    ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  have data : ∀ r∈({397,487,823,1279}:Finset ℕ), r.Prime ∧ r≠2 ∧ ¬8∣r-1 := by decide +kernel
  obtain ⟨pr,p2,bad⟩ := data p mem
  refine ⟨?_,fun d => bad (five_power_order_divisor (b:=5) (v:=2) pr p2
    (by simpa only [Nat.add_comm 1 (5^e)] using d) multiple)⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact odd_binary_blocked_by_negative_even_power (m:=22) (by decide +kernel)
      (by decide) odd (by decide)
  · exact odd_binary_blocked_by_period (m:=243) (by decide +kernel) (by decide) (by decide)
  · exact odd_binary_blocked_by_period (m:=411) (by decide +kernel) (by decide) (by decide)
  · exact odd_binary_blocked_by_period (m:=639) (by decide +kernel) (by decide) (by decide)

end Erdos1052.ForcedCore
