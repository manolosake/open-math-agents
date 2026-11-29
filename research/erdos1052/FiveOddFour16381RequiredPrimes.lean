import research.erdos1052.FiveOddFourMissing20479Certificate
import research.erdos1052.FiveOddFourMissing31249Certificate

/-! Two additional required primes once the suppliers of 397 and 8191 are fixed. -/

namespace Erdos1052.ForcedCore

theorem five_odd_four_16381_required_primes {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p) :
    ({20479,31249}:Finset ℕ)⊆P := by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl
  · exact five_odd_four_997_forces_20479_after_16381 prime balance ares no2mod3 minimum emin
      four e3 core no313 p997 p5839 source127 source997
  · exact five_odd_four_997_forces_31249_after_16381 prime balance ares no2mod3 minimum emin
      four e3 core no313 p997 p5839 source127 source997

end Erdos1052.ForcedCore
