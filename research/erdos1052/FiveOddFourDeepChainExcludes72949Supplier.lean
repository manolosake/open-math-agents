import research.erdos1052.FiveOddFourDeepChainExcludes72949Certificate
import research.erdos1052.FiveOddFourDeepChainLarge1459Supplier

/-! The remaining simple suppliers of 1459 in the large-19477 branch. -/

namespace Erdos1052.ForcedCore

theorem five_odd_four_1459_two_supplier_options_with_large_supplier_of_19477 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p) :
    ∀ r∈P, 1459∣r+1 → r=29179 ∨ r=46687 := by
  have no72949 : 72949∉P := fun hp =>
    five_odd_four_deep_chain_excludes_72949_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      hp source2557 source2539 source8191 source19477
  intro r hr dr
  rcases five_odd_four_1459_supplier_options_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 r hr dr with first|second|third
  · exact Or.inl first
  · exact Or.inr second
  · exact (no72949 (third ▸ hr)).elim

end Erdos1052.ForcedCore
