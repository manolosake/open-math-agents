import research.erdos1052.FiveOddDeepShifts
import research.erdos1052.FiveTerminalSeededSupplier

/-! Small optional primes in the deep odd-exponent branch must be supplied by simple shifts. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddDeepUnseededPrimes : Finset ℕ := {397,487,823,1249,1279,1459,1999,2539,2917,5077,8191}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_deep_small_unseeded {a e : ℕ} (odd : Odd a) (no3 : ¬3∣a) (deep : 2^9∣e) :
    ∀ p∈oddDeepUnseededPrimes, ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  intro p hp
  have data : ∀ r∈oddDeepUnseededPrimes, r.Prime ∧ r≠2 ∧ ¬1024∣r-1 := by decide +kernel
  obtain ⟨pr,p2,exclude⟩ := data p hp
  refine ⟨?_,fun d => exclude (five_power_order_divisor (b:=5) (v:=9) pr p2
    (by simpa only [Nat.add_comm 1 (5^e)] using d) deep)⟩
  simp only [oddDeepUnseededPrimes,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact odd_binary_blocked_by_negative_even_power (m:=22) (by decide +kernel) (by decide) odd (by decide)
  · exact odd_binary_blocked_by_period (m:=243) (by decide +kernel) (by decide) (by decide)
  · exact odd_binary_blocked_by_period (m:=411) (by decide +kernel) (by decide) (by decide)
  · exact odd_binary_blocked_by_negative_even_power (m:=78) (by decide +kernel) (by decide) odd (by decide)
  · exact odd_binary_blocked_by_period (m:=639) (by decide +kernel) (by decide) (by decide)
  · exact no_seed_of_three_in_order (b:=2) (m:=162) no3 (by decide +kernel) (by decide +kernel)
  · exact odd_binary_blocked_by_period (m:=333) (by decide +kernel) (by decide) (by decide)
  · exact no_seed_of_three_in_order (b:=2) (m:=846) no3 (by decide +kernel) (by decide +kernel)
  · exact odd_binary_blocked_by_negative_even_power (m:=486) (by decide +kernel) (by decide) odd (by decide)
  · exact odd_binary_blocked_by_negative_even_power (m:=2538) (by decide +kernel) (by decide) odd (by decide)
  · exact odd_binary_blocked_by_period (m:=13) (by decide +kernel) (by decide) (by decide)

theorem five_simple_supplier_from_seed_exclusion {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P, q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1)) = 2^(a+1)*5^e*(∏ q∈P,q))
    (mem : p∈P) (nb : ¬p∣2^a+1) (nf : ¬p∣1+5^e) :
    ∃ r∈P, p<r ∧ p∣r+1 := by
  have pData := prime p mem
  have lhs : p ∣ (2^a+1)*(1+5^e)*(∏ q∈P,(q+1)) := by
    rw [balance]
    exact (Finset.dvd_prod_of_mem (fun q=>q) mem).mul_left _
  rcases pData.1.dvd_mul.mp lhs with pf|shift
  · exact ((pData.1.dvd_mul.mp pf).elim nb nf).elim
  obtain ⟨r,hr,edge⟩ := (Prime.dvd_finsetProd_iff pData.1.prime _).mp shift
  have size := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    pData.1 pData.2 (prime r hr).1 (prime r hr).2 edge
  have lo := pData.1.two_le
  exact ⟨r,hr,by omega,edge⟩

theorem five_odd_deep_small_supplied {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no3 : ¬3∣a) (deep : 2^9∣e) :
    ∀ p∈oddDeepUnseededPrimes, p∈P → ∃ r∈P, p<r ∧ p∣r+1 := by
  intro p hp mem
  obtain ⟨nb,nf⟩ := five_odd_deep_small_unseeded odd no3 deep p hp
  exact five_simple_supplier_from_seed_exclusion prime balance mem nb nf

set_option maxRecDepth 12000 in
theorem five_odd_deep_high499_absent997 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (supplier : ∃ r∈P, 499∣r+1 ∧ 102793≤r) :
    (∀ p∈P, 499∣p+1 → 102793≤p) ∧ 997∉P := by
  obtain ⟨r,hr,dvd,large⟩ := supplier
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have floor (p : ℕ) (hp : p∈P) (d : 499∣p+1) : 102793≤p := by
    rwa [unique 499 (by decide +kernel) (by decide) (by decide) p hp r hr d dvd]
  exact ⟨floor,fun h => (by decide : ¬102793≤997) (floor 997 h (by decide))⟩

end Erdos1052.ForcedCore
