import research.erdos1052.FiveOddFourDeepChainHigh1249Certificate

/-! The simple supplier of 1249 when the supplier of 19477 is large. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 16000 in
theorem five_odd_four_1249_supplied_by_24979_with_large_supplier_of_19477 {a e : ℕ} {P : Finset ℕ}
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
    24979∈P ∧ ∀ r∈P, 1249∣r+1 → r=24979 := by
  have source73 : ∃ p∈P,73∣p+1 ∧ 1459≤p := ⟨1459,p1459,by decide,le_rfl⟩
  have p1249 := five_odd_four_997_forces_1249 prime balance odd no2mod3 minimum emin four core
    no313 p997 source73 source127 source997
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := by
    obtain ⟨p,hp,k,shift,_,lo⟩ := source997
    exact ⟨p,hp,⟨k,shift⟩,lo⟩
  have p487 := (five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin
    four core no313 p997 source997' 487 (by decide)).1
  obtain ⟨r,hr,dr,lo⟩ := five_odd_four_1249_needs_supplier prime balance odd no2mod3 four core p1249
  have below : r<159871 := by
    by_contra! upper
    exact five_odd_four_deep_chain_excludes_large_suppliers_of_1249_and_19477 prime balance odd a3
      no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
      source2557 source2539 source8191 source19477 ⟨r,hr,dr,upper⟩
  obtain ⟨k,shift⟩ := dr
  have rp := (prime _ hr).1
  have k6 := cofactor_mod_six rp (by omega) (no2mod3 _ hr) (by decide) shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr (by omega) shift
  have table : ∀ j : Fin 128, j.val%6=2 → 20≤j.val →
      (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=20 ∨ j.val=122 ∨ ∃ d∈({17,163,197}:Finset ℕ),
        1<d ∧ d<1249*j.val-1 ∧ d∣1249*j.val-1 := by decide +kernel
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have kbound : k<128 := by omega
  have klower : 20≤k := by omega
  have eq : r=24979 := by
    rcases table ⟨k,kbound⟩ k6 klower blocked with hit|collision|⟨d,_,unit,lt,dd⟩
    · change k=20 at hit
      omega
    · change k=122 at collision
      have d61 : 61∣r+1 := by rw [shift,collision]; decide
      have same := unique 61 (by decide) (by decide) (by decide) r hr 487 p487 d61 (by decide)
      omega
    · have form : 1249*k-1=r := by omega
      change d<1249*k-1 at lt
      change d∣1249*k-1 at dd
      rw [form] at lt dd
      rcases (Nat.dvd_prime rp).mp dd with one|whole
      · exact (Nat.lt_irrefl 1 (one ▸ unit)).elim
      · exact (Nat.lt_irrefl r (whole ▸ lt)).elim
  refine ⟨eq ▸ hr,?_⟩
  intro t ht dt
  exact (unique 1249 (prime _ p1249).1 (by decide) (by decide) t ht r hr dt ⟨k,shift⟩).trans eq

end Erdos1052.ForcedCore
