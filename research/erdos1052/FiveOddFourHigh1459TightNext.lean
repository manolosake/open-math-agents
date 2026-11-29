import research.erdos1052.FiveOddFourHigh1459TightCertificate
import research.erdos1052.FiveOddFour2557Next

/-! The required prime 2557 and its simple supplier when 1459 has a large supplier. -/

namespace Erdos1052.ForcedCore

theorem five_odd_four_2557_support_with_large_1459_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p) :
    2557∈P ∧ (∀ r∈P, 1279∣r+1 → r=2557) ∧
      ∃ r∈P, 2557∣r+1 ∧ (r=5113 ∨ 127849≤r) := by
  have p2557 := five_odd_four_997_forces_2557_with_large_1459_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  exact ⟨p2557,five_odd_four_2557_occupies_1279 prime balance p2557,
    five_odd_four_2557_supplier_cases prime balance odd fourDvd no2mod3 core p2557⟩

end Erdos1052.ForcedCore
