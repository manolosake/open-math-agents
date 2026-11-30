import research.erdos1052.FiveOddFourDeepChainThreeLargeAt46687Certificate

/-! In the 46687 branch, at least one of three suppliers takes its smallest value. -/

namespace Erdos1052.ForcedCore

theorem five_odd_four_46687_forces_one_small_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (p46687 : 46687∈P)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p) :
    389539∈P ∨ 1249939∈P ∨ 1867477∈P := by
  by_contra h
  push Not at h
  exact five_odd_four_deep_chain_excludes_three_large_suppliers_at_46687
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    p46687 source2557 source2539 source8191 source19477 h.1 h.2.1 h.2.2

end Erdos1052.ForcedCore
