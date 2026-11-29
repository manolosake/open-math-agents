import research.erdos1052.FiveOddFour997397
import research.erdos1052.FiveOddFour997487
import research.erdos1052.FiveOddFour997823
import research.erdos1052.FiveOddFour9971279
import research.erdos1052.FiveOddFour997Seeds

/-! Forced exterior primes and a larger floor for the next supplier of 997. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_997_four_sources {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P)
    (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (supplier : ∃ p∈P, 997∣p+1 ∧ 121633≤p) :
    ∀ p∈({397,487,823,1279}:Finset ℕ), p∈P ∧ ∃ r∈P, p<r ∧ p∣r+1 := by
  intro p hp
  have fourDvd : 4∣e := by
    use e/4
    omega
  obtain ⟨nb,nf⟩ := five_odd_four_four_candidates_unseeded odd fourDvd hp
  have mem : p∈P := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact five_odd_four_997_forces_397 prime balance odd no2mod3 minimum emin core no313 p997 supplier
    · exact five_odd_four_997_forces_487 prime balance odd no2mod3 minimum emin core no313 p997 supplier
    · exact five_odd_four_997_forces_823 prime balance odd no2mod3 minimum emin core no313 p997 supplier
    · exact five_odd_four_997_forces_1279 prime balance odd no2mod3 minimum emin core no313 p997 supplier
  exact ⟨mem,five_simple_supplier_from_seed_exclusion prime balance mem nb nf⟩

theorem five_odd_four_997_floor133597 {a e r k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (hr : r∈P) (shift : r+1=997*k) (rem : k%6=2) (lower : 121633≤r) : 133597≤r := by
  have forced := five_odd_four_997_forces_487 prime balance odd no2mod3 minimum emin core no313 p997
    ⟨r,hr,⟨k,shift⟩,lower⟩
  by_contra! upper
  have possibilities : k=122 ∨ k=128 := by omega
  rcases possibilities with rfl|rfl
  · obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    have div : 61∣r+1 := by rw [shift]; decide
    have same := unique 61 (by decide) (by decide) (by decide) r hr 487 forced div (by decide)
    omega
  · have eq : r=127615 := by omega
    subst r
    exact (by norm_num : ¬Nat.Prime 127615) (prime _ hr).1

end Erdos1052.ForcedCore
