import research.erdos1052.FiveOddFourHigh9739Profile
import research.erdos1052.FiveOddFourDeepChainSuppliers

/-! A weighted bound for the branch in which all five relevant suppliers are large. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourDeepChainSpecial : Finset ℕ := oddFourHigh1459Special ∪
  {1279,2557,127,2539,4999,5119,8191,487,9739,29179,46687,127849,126949,163819}

theorem five_odd_four_deep_chain_charge_1459 {a e missing : ℕ} {P special : Finset ℕ}
    {rows : List ParentWeight}
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (cap1459 : (1065070/1065033:ℚ)≤profileWeight rows 1459)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) :
    ∀ p∈P, 1459∣p+1 → 29179≤p → abundance p*profileWeight rows p≤profileWeight rows 1459 := by
  intro p hp div lower
  rcases five_odd_four_1459_large_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
  · exact link29179
  · rcases five_odd_four_1459_refined_high_supplier_cases prime balance no2mod3 core hp div large with rfl|tail
    · exact link46687
    · exact directed_profile_charge_at checked (by decide) tail
        ((show terminalFactor 72949≤1065070/1065033 by norm_num [terminalFactor]).trans cap1459)


/-- Bounds used for the four supplier charges refined independently of the common profile. -/
structure OddFourDeepChainSupplierCharges (P : Finset ℕ) (rows : List ParentWeight) : Prop where
  at8191 : ∀ p∈P, 8191∣p+1 → 163819≤p → abundance p*profileWeight rows p≤profileWeight rows 8191
  at4999 : ∀ p∈P, 4999∣p+1 → 5408917≤p → abundance p*profileWeight rows p≤profileWeight rows 4999
  at5119 : ∀ p∈P, 5119∣p+1 → 2620927≤p → abundance p*profileWeight rows p≤profileWeight rows 5119
  at127849 : ∀ p∈P, 127849∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 127849
  at29179 : ∀ p∈P, 29179∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 29179

theorem oddFourDeepChainSupplierCharges_default {a e missing : ℕ} {P special : Finset ℕ}
    {rows : List ParentWeight}
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (cap8191 : (131056/131055:ℚ)≤profileWeight rows 8191)
    (cap4999 : (5408918/5408916:ℚ)≤profileWeight rows 4999)
    (cap5119 : (2620928/2620926:ℚ)≤profileWeight rows 5119)
    (cap127849 : (15597578/15597576:ℚ)≤profileWeight rows 127849)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) :
    OddFourDeepChainSupplierCharges P rows := by
  constructor
  · intro p hp dp lower
    rcases five_odd_four_8191_refined_high_supplier_cases prime balance no2mod3 core hp dp lower with rfl|large
    · exact link163819
    · exact directed_profile_charge_at checked (by decide) large
        ((show terminalFactor 262111≤131056/131055 by norm_num [terminalFactor]).trans cap8191)
  · intro p _ _ lower
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 5408917≤5408918/5408916 by norm_num [terminalFactor]).trans cap4999)
  · intro p _ _ lower
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 2620927≤2620928/2620926 by norm_num [terminalFactor]).trans cap5119)
  · intro p hp dp
    have lower := five_odd_four_127849_supplier_floor prime balance no2mod3 core hp dp
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 15597577≤15597578/15597576 by norm_num [terminalFactor]).trans cap127849)
  · intro p hp dp
    have lower := five_odd_four_29179_supplier_floor prime balance no2mod3 core hp dp
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 4260133≤4260134/4260132 by norm_num [terminalFactor]).trans cap29179)

theorem five_odd_four_deep_chain_default_2539_charge {a e missing : ℕ}
    {P special : Finset ℕ} {rows : List ParentWeight}
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) :
    ∀ p∈P, 2539∣p+1 → 126949≤p → abundance p*profileWeight rows p≤profileWeight rows 2539 := by
  intro p hp div lower
  rcases five_odd_four_2539_refined_high_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
  · exact link126949
  · exact directed_profile_charge_at checked (by decide) large
      ((show terminalFactor 324991≤20312000/20311839 by norm_num [terminalFactor]).trans cap2539)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes_with_2539_charge_and_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (charge2539 : ∀ p∈P, 2539∣p+1 → 126949≤p →
      abundance p*profileWeight rows p≤profileWeight rows 2539)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (rootBound : OddFourHigh1459RootBound P rows missing cut iMax jCount minA tail)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge9739 : ∀ p∈P, 9739∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 9739)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have p2557 := five_odd_four_997_forces_2557_with_large_1459_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459
  have p2539 := five_odd_four_997_forces_2539_with_large_2557_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
  have p9739 := five_odd_four_997_forces_9739_with_large_8191_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := by
    obtain ⟨r,hr,k,h,_,lo⟩ := source997
    exact ⟨r,hr,⟨k,h⟩,lo⟩
  have p487 := (five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin four
    core no313 p997 source997' 487 (by decide)).1
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have boundFrom {q lo p : ℕ} (hq : q∈P) (q5 : q≠5) (hp : p∈P) (dp : q∣p+1)
      (source : ∃ r∈P, q∣r+1 ∧ lo≤r) : lo≤p := by
    obtain ⟨r,hr,dr,lr⟩ := source
    rwa [unique q (prime _ hq).1 (prime _ hq).2 (by simpa using q5) p hp r hr dp dr]
  apply five_odd_four_high1459_excludes_with_root_bound_sized cutMin checked slotCap iMin jMin tailBound aLower rootBound prime balance odd
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    mp m2 m5 absent charge1249 charge1459
  · intro p hp q hq sq notBase div
    have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases here : q∈oddFourDeepChainSpecial
    swap
    · exact chargeExtra p hp q hq sq here div
    rcases Finset.mem_union.mp here with base|extra
    · exact (notBase base).elim
    · simp only [Finset.mem_insert,Finset.mem_singleton] at extra
      rcases extra with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [five_odd_four_2557_occupies_1279 prime balance p2557 p hp dp]
        exact link2557
      · have lower := boundFrom hq (by decide) hp dp source2557
        rcases five_odd_four_2557_refined_high_supplier_cases prime balance no2mod3 core hp dp lower with rfl|large
        · exact link127849 hp
        · exact directed_profile_charge_at checked (by decide) large
            ((show terminalFactor 526741≤526742/526740 by norm_num [terminalFactor]).trans cap2557)
      · rw [unique 127 (by norm_num) (by decide) (by decide) p hp 2539 p2539 dp (by decide)]
        exact link2539
      · have lower := boundFrom hq (by decide) hp dp source2539
        exact charge2539 p hp dp lower
      · have lower := boundFrom hq (by decide) hp dp
          (five_odd_four_4999_needs_large_supplier prime balance no2mod3 core fourDvd p487 hq)
        exact supplierCharges.at4999 p hp dp lower
      · have lower := boundFrom hq (by decide) hp dp
          (five_odd_four_5119_needs_large_supplier prime balance no2mod3 core fourDvd p487 hq)
        exact supplierCharges.at5119 p hp dp lower
      · have lower := boundFrom hq (by decide) hp dp source8191
        exact supplierCharges.at8191 p hp dp lower
      · rw [unique 487 (by norm_num) (by decide) (by decide) p hp 9739 p9739 dp (by decide)]
        exact link9739
      · exact charge9739 p hp dp
      · exact supplierCharges.at29179 p hp dp
      · exact charge46687 p hp dp
      · exact supplierCharges.at127849 p hp dp
      · have lower := five_odd_four_126949_supplier_floor prime balance no2mod3 core hp dp
        exact directed_profile_charge_at checked (by decide) lower
          ((show terminalFactor 40623679≤40623680/40623678 by norm_num [terminalFactor]).trans cap126949)
      · have lower := five_odd_four_163819_supplier_floor prime balance no2mod3 core hp dp
        exact directed_profile_charge_at checked (by decide) lower
          ((show terminalFactor 65199961≤65199962/65199960 by norm_num [terminalFactor]).trans cap163819)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes_with_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (rootBound : OddFourHigh1459RootBound P rows missing cut iMax jCount minA tail)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge9739 : ∀ p∈P, 9739∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 9739)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have charge2539 := five_odd_four_deep_chain_default_2539_charge checked cap2539 link126949
    prime balance no2mod3 core
  exact five_odd_four_deep_chain_excludes_with_2539_charge_and_root_bound
    cutMin checked slotCap cap2557 charge2539 supplierCharges cap126949 cap163819 link127849 link2557
    link2539 link9739 iMin jMin tailBound aLower rootBound prime balance odd no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 mp m2
    m5 absent charge46687 charge1459 charge1249 charge9739 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes_with_conditional_127849_link {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge9739 : ∀ p∈P, 9739∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 9739)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_excludes_with_root_bound
    cutMin checked slotCap cap2557 cap2539 supplierCharges cap126949 cap163819 link127849 link126949
    link2557 link2539 link9739 iMin jMin tailBound aLower ⟨oddFourHigh1459KeepAt missing cut,fun _ _ h =>
    h,gap⟩ prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 mp m2 m5 absent charge46687 charge1459 charge1249
    charge9739 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes_with_supplier_charges_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge9739 : ∀ p∈P, 9739∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 9739)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_excludes_with_conditional_127849_link
    cutMin checked slotCap cap2557 cap2539 supplierCharges cap126949 cap163819 (fun _ => link127849)
    link126949 link2557 link2539 link9739 iMin jMin tailBound aLower gap prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 mp m2 m5 absent charge46687 charge1459 charge1249 charge9739 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes_with_46687_charge_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (3899425/3899394:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (131056/131055:ℚ)≤profileWeight rows 8191)
    (cap4999 : (5408918/5408916:ℚ)≤profileWeight rows 4999)
    (cap5119 : (2620928/2620926:ℚ)≤profileWeight rows 5119)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (cap127849 : (15597578/15597576:ℚ)≤profileWeight rows 127849)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge9739 : ∀ p∈P, 9739∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 9739)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_excludes_with_supplier_charges_sized cutMin checked slotCap
    ((show (526742/526740:ℚ)≤3899425/3899394 by norm_num).trans cap2557) cap2539
    (oddFourDeepChainSupplierCharges_default checked cap8191 cap4999 cap5119 cap127849 cap29179
      link163819 prime balance no2mod3 core)
    cap126949 cap163819 link127849 link126949 link2557 link2539 link9739
    iMin jMin tailBound aLower gap prime balance odd no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    mp m2 m5 absent charge46687 charge1459 charge1249 charge9739 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes_with_1459_charge_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (3899425/3899394:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (131056/131055:ℚ)≤profileWeight rows 8191)
    (cap4999 : (5408918/5408916:ℚ)≤profileWeight rows 4999)
    (cap5119 : (2620928/2620926:ℚ)≤profileWeight rows 5119)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (cap46687 : (933740/933738:ℚ)≤profileWeight rows 46687)
    (cap127849 : (15597578/15597576:ℚ)≤profileWeight rows 127849)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge9739 : ∀ p∈P, 9739∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 9739)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_excludes_with_46687_charge_sized
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap127849 cap126949 cap163819
    link127849 link126949 link163819 link2557 link2539 link9739 iMin jMin tailBound aLower gap prime balance
    odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 mp m2 m5 absent ?_ charge1459 charge1249 charge9739 chargeExtra
  intro p hp dp
  have lower := five_odd_four_46687_supplier_floor prime balance no2mod3 core hp dp
  exact directed_profile_charge_at checked (by decide) lower
    ((show terminalFactor 933739≤933740/933738 by norm_num [terminalFactor]).trans cap46687)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes_with_charges_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1459 : (1065070/1065033:ℚ)≤profileWeight rows 1459)
    (cap2557 : (3899425/3899394:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (131056/131055:ℚ)≤profileWeight rows 8191)
    (cap4999 : (5408918/5408916:ℚ)≤profileWeight rows 4999)
    (cap5119 : (2620928/2620926:ℚ)≤profileWeight rows 5119)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (cap46687 : (933740/933738:ℚ)≤profileWeight rows 46687)
    (cap127849 : (15597578/15597576:ℚ)≤profileWeight rows 127849)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge9739 : ∀ p∈P, 9739∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 9739)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_excludes_with_1459_charge_sized
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949
    cap163819 link127849 link126949 link163819 link2557 link2539 link9739 iMin jMin tailBound aLower gap
    prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 mp m2 m5 absent ?_ charge1249 charge9739 chargeExtra
  exact five_odd_four_deep_chain_charge_1459 checked cap1459 link29179 link46687 prime balance no2mod3 core

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes_with_charges {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1459 : (1065070/1065033:ℚ)≤profileWeight rows 1459)
    (cap2557 : (3899425/3899394:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (131056/131055:ℚ)≤profileWeight rows 8191)
    (cap4999 : (5408918/5408916:ℚ)≤profileWeight rows 4999)
    (cap5119 : (2620928/2620926:ℚ)≤profileWeight rows 5119)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (cap46687 : (933740/933738:ℚ)≤profileWeight rows 46687)
    (cap127849 : (15597578/15597576:ℚ)≤profileWeight rows 127849)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt missing cut) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge9739 : ∀ p∈P, 9739∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 9739)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_excludes_with_charges_sized
    (iMax:=20) (jCount:=9) (tail:=1/(1-directedRootTailLoss))
    cutMin checked slotCap cap1459 cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap46687 cap127849
    cap126949 cap163819 link29179 link46687 link127849 link126949 link163819 link2557 link2539 link9739 (by
    decide) (by decide) directedRootTailFactor_legacy_le minimum ?_ prime balance odd no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 mp m2 m5 absent
    charge1249 charge9739 chargeExtra
  simpa only [directedRootRectangleAt,div_eq_mul_inv,one_div,one_mul] using gap

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes_with {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (24980/24978:ℚ)≤profileWeight rows 1249)
    (cap1459 : (1065070/1065033:ℚ)≤profileWeight rows 1459)
    (cap2557 : (3899425/3899394:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (131056/131055:ℚ)≤profileWeight rows 8191)
    (cap4999 : (5408918/5408916:ℚ)≤profileWeight rows 4999)
    (cap5119 : (2620928/2620926:ℚ)≤profileWeight rows 5119)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (cap46687 : (933740/933738:ℚ)≤profileWeight rows 46687)
    (cap127849 : (15597578/15597576:ℚ)≤profileWeight rows 127849)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt missing cut) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge9739 : ∀ p∈P, 9739∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 9739)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  apply five_odd_four_deep_chain_excludes_with_charges cutMin checked slotCap cap1459 cap2557 cap2539
    cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949 cap163819
    link29179 link46687 link127849 link126949 link163819 link2557 link2539 link9739 gap
    prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 mp m2 m5 absent
  · intro p _ _ lo
    exact directed_profile_charge_at checked (by decide) lo
      ((show terminalFactor 24979≤24980/24978 by norm_num [terminalFactor]).trans cap1249)
  · exact charge9739
  · exact chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_excludes {a e cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainSpecial (oddFourHigh1459Edge 11) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (24980/24978:ℚ)≤profileWeight rows 1249)
    (cap1459 : (1065070/1065033:ℚ)≤profileWeight rows 1459)
    (cap2557 : (3899425/3899394:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (131056/131055:ℚ)≤profileWeight rows 8191)
    (cap4999 : (5408918/5408916:ℚ)≤profileWeight rows 4999)
    (cap5119 : (2620928/2620926:ℚ)≤profileWeight rows 5119)
    (cap9739 : (486950/486948:ℚ)≤profileWeight rows 9739)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (cap46687 : (933740/933738:ℚ)≤profileWeight rows 46687)
    (cap127849 : (15597578/15597576:ℚ)≤profileWeight rows 127849)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt 11 cut) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source9739 : ∃ p∈P,9739∣p+1 ∧ 486949≤p) : False := by
  have absent : 11∉P := fun h => no2mod3 11 h (by decide)
  have p9739 := five_odd_four_997_forces_9739_with_large_8191_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  obtain ⟨t,ht,dt,lt⟩ := source9739
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  apply five_odd_four_deep_chain_excludes_with cutMin checked slotCap cap1249 cap1459 cap2557 cap2539
    cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949 cap163819
    link29179 link46687 link127849 link126949 link163819 link2557 link2539 link9739 gap
    prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 (by decide) (by decide) (by decide) absent
  · intro p hp dp
    have lower : 486949≤p := by
      rwa [unique 9739 (prime _ p9739).1 (by decide) (by decide) p hp t ht dp dt]
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 486949≤486950/486948 by norm_num [terminalFactor]).trans cap9739)
  · intro _ _ _ _ yes no _
    exact (no yes).elim

end Erdos1052.ForcedCore
