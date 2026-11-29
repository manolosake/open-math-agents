import research.erdos1052.FiveOddFourDeepChainHigh24979Certificate
import research.erdos1052.FiveOddFourDeepChainHigh19477Missing31249

/-! Supplier alternatives in the large-19477 branch. -/

namespace Erdos1052.ForcedCore

theorem five_odd_four_31249_five_seed_requires_217 {e : ℕ} (seed : 31249∣1+5^e) : 217∣e := by
  have seven := five_odd_four_31249_five_seed_requires_seven seed
  have z := (ZMod.natCast_eq_zero_iff (1+5^e) 31249).mpr seed
  push_cast at z
  have negative : (5:ZMod 31249)^e=-1 := by linear_combination z
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have power : (5:ZMod 31249)^56=7263 := by decide +kernel
  have cycle : ((5:ZMod 31249)^56)^31=1 := by rw [power]; decide +kernel
  have nontrivial : (5:ZMod 31249)^56≠1 := by rw [power]; decide +kernel
  have order : orderOf ((5:ZMod 31249)^56)=31 := by
    simpa using (orderOf_eq_prime_pow (p:=31) (n:=0) (x:=((5:ZMod 31249)^56))
      (by simpa using nontrivial) (by simpa using cycle))
  have unity : ((5:ZMod 31249)^56)^e=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,negative,(show Even 56 by decide).neg_one_pow]
  have thirtyOne := order ▸ orderOf_dvd_of_pow_eq_one unity
  exact (show Nat.Coprime 7 31 by decide).mul_dvd_of_dvd_of_dvd seven thirtyOne

theorem five_odd_four_small_supplier_of_24979_or_31249 {a e : ℕ} {P : Finset ℕ}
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
    49957∈P ∨ 62497∈P ∨ 868∣e := by
  have p24979 := (five_odd_four_1249_supplied_by_24979_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477).1
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨r,hr,dr,first⟩ := five_odd_four_24979_supplier_cases
    prime balance a3 fourDvd no2mod3 core p24979
  rcases first with small|large
  · exact Or.inl (small ▸ hr)
  by_cases seed : 31249∣1+5^e
  · have div := (show Nat.Coprime 4 217 by decide).mul_dvd_of_dvd_of_dvd fourDvd
      (five_odd_four_31249_five_seed_requires_217 seed)
    exact Or.inr (Or.inr div)
  have p31249 := five_odd_four_997_forces_31249_with_large_supplier_of_19477 prime balance odd a3
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
    source2539 source8191 source19477
  obtain ⟨t,ht,dt,third⟩ := five_odd_four_31249_supplier_cases_of_no_five_seed
    prime balance odd seed no2mod3 core p31249
  rcases third with small|large31249
  · exact Or.inr (Or.inl (small ▸ ht))
  · exact (five_odd_four_deep_chain_excludes_large_suppliers_of_24979_and_31249
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477
      ⟨r,hr,dr,large⟩ ⟨t,ht,dt,large31249⟩).elim

end Erdos1052.ForcedCore
