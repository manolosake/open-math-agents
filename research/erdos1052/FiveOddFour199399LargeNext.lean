import research.erdos1052.FiveOddFour997Next73Certificate
import research.erdos1052.FiveOddFour199399Next

/-! A stronger floor for the next simple supplier after 199399. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private def extraExcluded : Finset ℕ :=
  {61,103,109,199,233,271,283,499,523,601,643,661,709,991}

set_option maxRecDepth 16000 in
private theorem cofactor_excluded {a e r k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (p397 : 397∈P) (p487 : 487∈P) (p823 : 823∈P) (p997 : 997∈P)
    (hr : r∈P) (large : 997<r) (shift : r+1=199399*k) :
    ∀ d∈extraExcluded, ¬d∣k := by
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have excludes (p q : ℕ) (qp : q.Prime) (q2 : q≠2) (q5 : q∉({5}:Finset ℕ))
      (d : q∣p+1) (no : q∉P) : p∉P :=
    fun mem => no (close q qp q2 q5 p mem d)
  have noMod (q : ℕ) (r : q%3=2) : q∉P := fun h => no2mod3 q h r
  have no109 := excludes 109 11 (by decide) (by decide) (by decide) (by decide) (noMod 11 (by decide))
  have no271 := excludes 271 17 (by decide) (by decide) (by decide) (by decide) (noMod 17 (by decide))
  have no283 := excludes 283 71 (by decide) (by decide) (by decide) (by decide) (noMod 71 (by decide))
  have no523 := excludes 523 131 (by decide) (by decide) (by decide) (by decide) (noMod 131 (by decide))
  have no331 := excludes 331 83 (by decide) (by decide) (by decide) (by decide) (noMod 83 (by decide))
  have no661 := excludes 661 331 (by decide) (by decide) (by decide) (by decide) no331
  have no709 := excludes 709 71 (by decide) (by decide) (by decide) (by decide) (noMod 71 (by decide))
  have no643 := excludes 643 23 (by decide) (by decide) (by decide) (by decide) (noMod 23 (by decide))
  have no601 : 601∉P := by
    intro mem
    exact (by decide : (601:ℕ)≠13) (unique 7 (by decide) (by decide) (by decide)
      601 mem 13 (core (by decide)) (by decide) (by decide))
  have no991 : 991∉P := by
    intro mem
    exact (by decide : (991:ℕ)≠61) (unique 31 (by decide) (by decide) (by decide)
      991 mem 61 (core (by decide)) (by decide) (by decide))
  have occupied (q s : ℕ) (qp : q.Prime) (q2 : q≠2) (q5 : q∉({5}:Finset ℕ))
      (hs : s∈P) (ds : q∣s+1) (sm : s≤997) : ¬q∣k := by
    intro d
    have same := unique q qp q2 q5 r hr s hs (shift.symm ▸ d.mul_left 199399) ds
    exact (ne_of_gt (lt_of_le_of_lt sm large)) same
  have absent (q : ℕ) (qp : q.Prime) (q2 : q≠2) (q5 : q∉({5}:Finset ℕ)) (no : q∉P) : ¬q∣k :=
    fun d => no (close q qp q2 q5 r hr (shift.symm ▸ d.mul_left 199399))
  intro d hd
  simp only [extraExcluded,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact occupied 61 487 (by decide) (by decide) (by decide) p487 (by decide) (by decide)
  · exact occupied 103 823 (by decide) (by decide) (by decide) p823 (by decide) (by decide)
  · exact absent 109 (by decide) (by decide) (by decide) no109
  · exact occupied 199 397 (by decide) (by decide) (by decide) p397 (by decide) (by decide)
  · exact absent 233 (by decide) (by decide) (by decide) (noMod 233 (by decide))
  · exact absent 271 (by decide) (by decide) (by decide) no271
  · exact absent 283 (by decide) (by decide) (by decide) no283
  · exact occupied 499 997 (by decide) (by decide) (by decide) p997 (by decide) (by decide)
  · exact absent 523 (by decide) (by decide) (by decide) no523
  · exact absent 601 (by decide) (by decide) (by decide) no601
  · exact absent 643 (by decide) (by decide) (by decide) no643
  · exact absent 661 (by decide) (by decide) (by decide) no661
  · exact absent 709 (by decide) (by decide) (by decide) no709
  · exact absent 991 (by decide) (by decide) (by decide) no991

private theorem small_cofactors {k : ℕ} (hk : 152≤k) (small : k<2000) (mod6 : k%6=2) :
    ∃ i : Fin 308, 152+6*i.val=k := by
  refine ⟨⟨(k-152)/6,by omega⟩,?_⟩
  dsimp
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem cofactor_table :
    ∀ i : Fin 308, let j := 152+6*i.val
      (∀ d∈(oddFour997BadCofactors ∪ extraExcluded), ¬d∣j) →
      ∃ d∈({5,7,11,13,17,19,23,29,31,37,43,47,53,59,61,71,103,113,163,173,199,271,281,
        353,677,757,1381,2521,2753,4969,5003,8597,10987,12281,13469}:Finset ℕ),
        1<d ∧ d<199399*j-1 ∧ d∣199399*j-1 := by
  decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_199399_has_supplier_at_least_398797999 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1)
    (p997 : 997∈P) (p199399 : 199399∈P) :
    ∃ r∈P, 199399∣r+1 ∧ 398797999≤r := by
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  have p29112253 := five_odd_four_997_excludes_first_successor prime balance
    odd no2mod3 minimum emin core no313 p997 p199399
  have hasSupply : ∃ p∈P, 997∣p+1 ∧ 121633≤p := ⟨199399,p199399,by decide,by decide⟩
  have forced := five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin
    four core no313 p997 hasSupply
  obtain ⟨r,hr,div,lower⟩ :=
    five_odd_four_199399_needs_large_supplier prime balance no2mod3 core fourDvd p199399
  have rLarge : 997<r := lt_of_lt_of_le (by decide) lower
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have rem : r%6=1 := prime_mod_six_of_no2mod3 rp (lt_trans (by decide) rLarge) (no2mod3 r hr)
  have sum6 : (r+1)%6=2 := by rw [Nat.add_mod,rem]
  have k6 : k%6=2 := calc
    k%6 = ((199399%6)*(k%6))%6 := by rw [show 199399%6=1 by decide, one_mul, Nat.mod_mod]
    _ = (199399*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6
  have k146 : 146≤k := by
    by_contra! small
    have lt := Nat.mul_lt_mul_of_pos_left small (by decide : 0<199399)
    have ge : 29112254≤199399*k := shift ▸ Nat.succ_le_succ lower
    exact (not_lt_of_ge ge) lt
  have nd : k≠146 := by
    intro hit
    have eq : r+1=29112253+1 := by rw [shift,hit]
    exact p29112253 (Nat.succ.inj eq ▸ hr)
  have k152 : 152≤k := by
    clear shift
    omega
  have basic := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) rLarge) shift
  have extra := cofactor_excluded prime balance no2mod3 core (forced 397 (by decide)).1
    (forced 487 (by decide)).1 (forced 823 (by decide)).1 p997 hr rLarge shift
  have filters (d : ℕ) (hd : d∈oddFour997BadCofactors ∪ extraExcluded) : ¬d∣k :=
    (Finset.mem_union.mp hd).elim (basic d) (extra d)
  have k2000 : 2000≤k := by
    by_contra! small
    obtain ⟨i,eq⟩ := small_cofactors k152 small k6
    have composite := cofactor_table i
    simp only [eq] at composite
    obtain ⟨d,_,lo,hi,div⟩ := composite filters
    have eqr : 199399*k-1=r := by rw [←shift,Nat.add_sub_cancel]
    rw [eqr] at hi div
    rcases (Nat.dvd_prime rp).mp div with one|whole
    · exact (Nat.lt_irrefl 1) (one ▸ lo)
    · exact (Nat.lt_irrefl r) (whole ▸ hi)
  exact Nat.le_of_succ_le_succ (by simpa only [←shift] using Nat.mul_le_mul_left 199399 k2000)

end Erdos1052.ForcedCore
