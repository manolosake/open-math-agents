import research.erdos1052.FiveOddFour29179MediumCofactors
import research.erdos1052.FiveOddFourDeepChainThreeLargeAt29179Supplier

/-! The first possible primes beyond the required support in the 29179 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour29179FirstExteriorChoices : Finset ℕ :=
  {126949,127849,131071,163819,199399,199999,204793,255847}

private def supportUpTo255847 : Finset ℕ :=
  oddFour29179RequiredSupport ∪ oddFour29179FirstExteriorChoices

set_option maxRecDepth 16000 in
private theorem small_smooth_shift_is_bounded {r : ℕ} (prime : r.Prime) (res : r%6=1)
    (small : r<255848) (factors : ∀ d : ℕ, d.Prime → d≠2 → d∣r+1 → d=5) :
    r∈supportUpTo255847 := by
  obtain ⟨i,j,formula⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : r+1≠0) factors
  have iPower : 2^i≤r+1 := Nat.le_of_dvd (by omega) ⟨5^j,formula⟩
  have jPower : 5^j≤r+1 := Nat.le_of_dvd (by omega) ⟨2^i,formula.trans (Nat.mul_comm ..)⟩
  have iBound : i<18 := by
    by_contra! large
    have tooBig := (Nat.pow_le_pow_right (by decide : 0<2) large).trans iPower
    norm_num at tooBig
    omega
  have jBound : j<8 := by
    by_contra! large
    have tooBig := (Nat.pow_le_pow_right (by decide : 0<5) large).trans jPower
    norm_num at tooBig
    omega
  have table : ∀ i : Fin 18, ∀ j : Fin 8,
      let x := 2^i.val*5^j.val-1
      x<255848 → x%6=1 → x∈supportUpTo255847 ∨ x=1 ∨
        ∃ d∈({7,11,17,19,23,29,31}:Finset ℕ), 1<d ∧ d<x ∧ d∣x := by decide +kernel
  have check := table ⟨i,iBound⟩ ⟨j,jBound⟩
  change (2^i*5^j-1)<255848 → (2^i*5^j-1)%6=1 →
    2^i*5^j-1∈supportUpTo255847 ∨ 2^i*5^j-1=1 ∨
      ∃ d∈({7,11,17,19,23,29,31}:Finset ℕ), 1<d ∧ d<2^i*5^j-1 ∧ d∣2^i*5^j-1 at check
  rw [←formula,Nat.add_sub_cancel] at check
  rcases check small res with membership|one|⟨d,_,low,high,div⟩
  · exact membership
  · have := prime.two_le
    omega
  · have := (Nat.dvd_prime prime).mp div
    omega

private def largerShiftFactors : Finset ℕ :=
  {20479,31981,41149,49957,49999,62497,79999,81919,102397,126949,127849}

set_option maxRecDepth 16000 in
private theorem short_shift_of_larger_factor {d r : ℕ} (rp : r.Prime) (rLarge : 3<r)
    (res : r%3≠2) (hd : d∈largerShiftFactors) (divides : d∣r+1) (small : r<255848) :
    r∈supportUpTo255847 := by
  have spec : ∀ d∈largerShiftFactors, 20479≤d ∧ d%6=1 := by decide +kernel
  obtain ⟨dMin,dRes⟩ := spec d hd
  obtain ⟨k,shift⟩ := divides
  have kRes := cofactor_mod_six rp rLarge res dRes shift
  have kMax : k<14 := by
    by_contra! large
    have lower := Nat.mul_le_mul dMin large
    have target : 20479*14≤r+1 := shift ▸ lower
    omega
  have smallCofactor : k∈({2,8}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have identity : d*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  have table : ∀ d∈largerShiftFactors, ∀ k∈({2,8}:Finset ℕ),
      let x := d*k-1
      x<255848 → x∈supportUpTo255847 ∨
        ∃ j∈({7,11,13,17,19,167,173,193}:Finset ℕ), 1<j ∧ j<x ∧ j∣x := by decide +kernel
  have check := table d hd k smallCofactor
  change d*k-1<255848 → d*k-1∈supportUpTo255847 ∨
    ∃ j∈({7,11,13,17,19,167,173,193}:Finset ℕ), 1<j ∧ j<d*k-1 ∧ j∣d*k-1 at check
  rw [identity] at check
  rcases check small with known|⟨j,_,jMin,jMax,jDiv⟩
  · exact known
  · have impossible := (Nat.dvd_prime rp).mp jDiv
    omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_exterior_choices_up_to_255847 {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : 4∣e) (no313 : ∀ p∈P,¬313∣p+1) (required : oddFour29179RequiredSupport⊆P)
    (source997 : ∃ r∈P, ∃ k : ℕ, r+1=997*k ∧ k%6=2 ∧ 121633≤r)
    (source2539 : ∃ r∈P, 2539∣r+1 ∧ 126949≤r)
    (source2557 : ∃ r∈P, 2557∣r+1 ∧ 127849≤r)
    (source8191 : ∃ r∈P, 8191∣r+1 ∧ 163819≤r)
    (source19477 : ∃ r∈P, 19477∣r+1 ∧ 389539≤r)
    (mem : p∈P) (small : p<255848) :
    p∈oddFour29179RequiredSupport ∨ p∈oddFour29179FirstExteriorChoices := by
  have core : oddFourCore⊆P := fun _ hp =>
    required (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have source997' : ∃ r∈P, 997∣r+1 ∧ 133597≤r := by
    obtain ⟨r,hr,k,shift,rem,lower⟩ := source997
    exact ⟨r,hr,⟨k,shift⟩,five_odd_four_997_floor133597 prime balance odd no2mod3 minimum emin
      core no313 (required (by decide +kernel)) hr shift rem lower⟩
  have source5119 := five_odd_four_5119_needs_large_supplier prime balance no2mod3 core four
    (required (by decide +kernel)) (required (by decide +kernel))
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have bounded : p∈supportUpTo255847 := by
    induction p using Nat.strong_induction_on with
    | h r earlier =>
      by_contra absent
      obtain ⟨rp,r2⟩ := prime r mem
      have r3 : r≠3 := by rintro rfl; exact absent (by decide +kernel)
      have rLarge : 3<r := by have := rp.two_le; omega
      have r6 := prime_mod_six_of_no2mod3 rp rLarge (no2mod3 r mem)
      apply absent (small_smooth_shift_is_bounded rp r6 small ?_)
      intro d dp d2 div
      by_contra d5
      have ordinary : d∉({5}:Finset ℕ) := by simpa using d5
      have dmem := close d dp d2 ordinary r mem div
      have twice := child_size rp r2 dp d2 (by simpa only [Nat.add_comm] using div)
      have known := earlier d (by omega) dmem (by omega)
      have classify : ∀ d∈supportUpTo255847, d≤127924 →
          d∈oddFour29179OccupiedSlots.map Prod.fst ∨ d∈largerShiftFactors ∨
          d∈({3,313,997,2539,2557,4999,5119,8191,12703,12799,19477,29179}:Finset ℕ) := by
        decide +kernel
      rcases classify d known (by omega) with occupied|later|others
      · obtain ⟨⟨d',s⟩,hs,eq⟩ := List.mem_map.mp occupied
        dsimp at eq
        subst d'
        have supports : ∀ x∈oddFour29179OccupiedSlots, x.2∈oddFour29179RequiredSupport := by
          decide +kernel
        have knownSupplier := five_odd_four_29179_occupied_shift prime balance required hs dp d2 d5 mem div
        exact absent (Finset.mem_union_left _ (knownSupplier.symm ▸ supports (d,s) hs))
      · exact absent (short_shift_of_larger_factor rp rLarge (no2mod3 r mem) later div small)
      have transfer {lower : ℕ} (source : ∃ s∈P, d∣s+1 ∧ lower ≤ s) : lower ≤ r := by
        obtain ⟨s,hs,sd,bound⟩ := source
        exact (unique d dp d2 ordinary r mem s hs div sd).symm ▸ bound
      simp only [Finset.mem_insert,Finset.mem_singleton] at others
      rcases others with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · omega
      · exact no313 r mem div
      · have floor := transfer source997'
        obtain ⟨k,shift⟩ := div
        have rem := cofactor_mod_six rp rLarge (no2mod3 r mem) (by decide : 997%6=1) shift
        rcases five_odd_four_997_supplier_cases prime balance no2mod3 core mem floor shift rem with eq|large
        · exact absent (eq.symm ▸ (show 199399∈supportUpTo255847 by decide +kernel))
        · omega
      · rcases five_odd_four_2539_refined_high_supplier_cases prime balance no2mod3 core mem div
          (transfer source2539) with eq|large
        · exact absent (eq.symm ▸ (show 126949∈supportUpTo255847 by decide +kernel))
        · omega
      · rcases five_odd_four_2557_refined_high_supplier_cases prime balance no2mod3 core mem div
          (transfer source2557) with eq|large
        · exact absent (eq.symm ▸ (show 127849∈supportUpTo255847 by decide +kernel))
        · omega
      · have := five_odd_four_29179_4999_medium_supplier_cases prime balance no2mod3 no313 required mem div
        omega
      · have := transfer source5119
        omega
      · rcases five_odd_four_8191_refined_high_supplier_cases prime balance no2mod3 core mem div
          (transfer source8191) with eq|large
        · exact absent (eq.symm ▸ (show 163819∈supportUpTo255847 by decide +kernel))
        · omega
      · have := five_odd_four_29179_12703_supplier_cases prime balance no2mod3 no313 required mem div
        omega
      · have := five_odd_four_29179_12799_supplier_cases prime balance no2mod3 no313 required mem div
        omega
      · have := transfer source19477
        omega
      · have := five_odd_four_29179_medium_supplier_cases prime balance no2mod3 no313 required mem div
        omega
  exact Finset.mem_union.mp bounded

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_least_exterior_prime {a e : ℕ} {P : Finset ℕ}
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
    ∃ r∈P \ oddFour29179RequiredSupport, r∈oddFour29179FirstExteriorChoices ∧
      ∀ q∈P \ oddFour29179RequiredSupport, r≤q := by
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have one := five_odd_four_29179_forces_one_of_three_small_suppliers prime balance odd a3 no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have upper : ∃ r∈P \ oddFour29179RequiredSupport, r≤255847 := by
    rcases one with h|h|h
    · exact ⟨199399,Finset.mem_sdiff.mpr ⟨h,by decide +kernel⟩,by decide⟩
    · exact ⟨255847,Finset.mem_sdiff.mpr ⟨h,by decide +kernel⟩,by decide⟩
    · exact ⟨204793,Finset.mem_sdiff.mpr ⟨h,by decide +kernel⟩,by decide⟩
  obtain ⟨p,hp,upper⟩ := upper
  let extra := P \ oddFour29179RequiredSupport
  have nonempty : extra.Nonempty := ⟨p,hp⟩
  let r := extra.min' nonempty
  have rm : r∈extra := Finset.min'_mem _ _
  have le : r≤255847 := (Finset.min'_le _ p hp).trans upper
  have choices := five_odd_four_29179_exterior_choices_up_to_255847 prime balance odd no2mod3 minimum emin
    (show 4∣e from ⟨e/4,by omega⟩) no313 required source997 source2539 source2557 source8191 source19477
    (Finset.mem_sdiff.mp rm).1 (by omega)
  exact ⟨r,rm,choices.resolve_left (Finset.mem_sdiff.mp rm).2,fun q hq => Finset.min'_le _ q hq⟩

end Erdos1052.ForcedCore
