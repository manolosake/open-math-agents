import research.erdos1052.FiveOddFour1459SmallSupplierCases

/-! The weighted profile with a large simple supplier of 19477. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourDeepChainHigh19477Special : Finset ℕ := insert 19477 (insert 389539 oddFourDeepChainSpecial)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with_2539_charge_and_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (charge2539 : ∀ p∈P, 2539∣p+1 → 126949≤p →
      abundance p*profileWeight rows p≤profileWeight rows 2539)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (rootBound : OddFourHigh1459RootBound P rows missing cut iMax jCount minA tail)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (chargeHighExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh19477Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  obtain ⟨p19477,occupied⟩ := five_odd_four_9739_supplied_by_19477_after_large_8191
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191
  have p9739 := five_odd_four_997_forces_9739_with_large_8191_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  apply five_odd_four_deep_chain_excludes_with_2539_charge_and_root_bound cutMin checked slotCap cap2557 charge2539
    supplierCharges cap126949 cap163819
    link127849 link2557 link2539 link9739 iMin jMin tailBound aLower rootBound
    prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 mp m2 m5 absent charge46687 charge1459 charge1249
  · intro p hp div
    rw [occupied p hp div]
    exact link19477
  · intro p hp q hq sq notBase div
    have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases oldSpecial : q∈oddFourDeepChainHigh19477Special
    swap
    · exact chargeHighExtra p hp q hq sq oldSpecial div
    simp only [oddFourDeepChainHigh19477Special,Finset.mem_insert] at oldSpecial
    rcases oldSpecial with rfl|rfl|base
    · obtain ⟨r,hr,dr,lr⟩ := source19477
      have lower : 389539≤p := by
        rwa [unique 19477 (prime _ p19477).1 (by decide) (by decide) p hp r hr dp dr]
      exact charge19477 p hp dp lower
    · obtain ⟨r,hr,dr,lr⟩ := five_odd_four_389539_needs_large_supplier
        prime balance a3 fourDvd no2mod3 core p9739 hq
      have lower : 49860991≤p := by
        rwa [unique 389539 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 49860991≤49860992/49860990 by norm_num [terminalFactor]).trans cap389539)
    · exact (notBase base).elim

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (rootBound : OddFourHigh1459RootBound P rows missing cut iMax jCount minA tail)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (chargeHighExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh19477Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have charge2539 := five_odd_four_deep_chain_default_2539_charge checked cap2539 link126949
    prime balance no2mod3 core
  exact five_odd_four_deep_chain_high19477_excludes_with_2539_charge_and_root_bound
    cutMin checked slotCap cap2557 charge2539 supplierCharges cap126949 cap163819 cap389539
    link127849 link2557 link2539 link9739 link19477 iMin jMin tailBound aLower rootBound prime
    balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent charge46687 charge1459 charge1249
    charge19477 chargeHighExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with_conditional_127849_link {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (chargeHighExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh19477Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_high19477_excludes_with_root_bound
    cutMin checked slotCap cap2557 cap2539 supplierCharges cap126949 cap163819 cap389539 link127849
    link126949 link2557 link2539 link9739 link19477 iMin jMin tailBound aLower ⟨oddFourHigh1459KeepAt
    missing cut,fun _ _ h => h,gap⟩ prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent
    charge46687 charge1459 charge1249 charge19477 chargeHighExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with_supplier_charges_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (chargeHighExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh19477Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_high19477_excludes_with_conditional_127849_link
    cutMin checked slotCap cap2557 cap2539 supplierCharges cap126949 cap163819 cap389539 (fun _ =>
    link127849) link126949 link2557 link2539 link9739 link19477 iMin jMin tailBound aLower gap prime
    balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent charge46687 charge1459 charge1249
    charge19477 chargeHighExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with_46687_charge_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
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
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge46687 : ∀ p∈P, 46687∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 46687)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (chargeHighExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh19477Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_high19477_excludes_with_supplier_charges_sized cutMin checked slotCap
    ((show (526742/526740:ℚ)≤3899425/3899394 by norm_num).trans cap2557) cap2539
    (oddFourDeepChainSupplierCharges_default checked cap8191 cap4999 cap5119 cap127849 cap29179
      link163819 prime balance no2mod3 core)
    cap126949 cap163819 cap389539 link127849 link126949 link2557 link2539 link9739 link19477
    iMin jMin tailBound aLower gap prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    mp m2 m5 absent charge46687 charge1459 charge1249 charge19477 chargeHighExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with_1459_charge_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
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
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1459 : ∀ p∈P, 1459∣p+1 → 29179≤p →
      abundance p*profileWeight rows p≤profileWeight rows 1459)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (chargeHighExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh19477Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_high19477_excludes_with_46687_charge_sized
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap127849 cap126949 cap163819
    cap389539 link127849 link126949 link163819 link2557 link2539 link9739 link19477 iMin jMin tailBound
    aLower gap prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent ?_ charge1459 charge1249
    charge19477 chargeHighExtra
  intro p hp dp
  have lower := five_odd_four_46687_supplier_floor prime balance no2mod3 core hp dp
  exact directed_profile_charge_at checked (by decide) lower
    ((show terminalFactor 933739≤933740/933738 by norm_num [terminalFactor]).trans cap46687)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with_supplier_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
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
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (chargeHighExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh19477Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_high19477_excludes_with_1459_charge_sized
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949
    cap163819 cap389539 link127849 link126949 link163819 link2557 link2539 link9739 link19477 iMin jMin
    tailBound aLower gap prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127
    source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent ?_ charge1249
    charge19477 chargeHighExtra
  exact five_odd_four_deep_chain_charge_1459 checked cap1459 link29179 link46687 prime balance no2mod3 core

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with_profile_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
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
    (cap19477 : (389540/389538:ℚ)≤profileWeight rows 19477)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (chargeHighExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh19477Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_high19477_excludes_with_supplier_sized
    cutMin checked slotCap cap1459 cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap46687 cap127849
    cap126949 cap163819 cap389539 link29179 link46687 link127849 link126949 link163819 link2557 link2539
    link9739 link19477 iMin jMin tailBound aLower gap prime balance odd a3 no2mod3 minimum emin four core
    no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5
    absent charge1249 ?_ chargeHighExtra
  intro p _ _ lo
  exact directed_profile_charge_at checked (by decide) lo
    ((show terminalFactor 389539≤389540/389538 by norm_num [terminalFactor]).trans cap19477)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with_profile {a e missing cut : ℕ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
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
    (cap19477 : (389540/389538:ℚ)≤profileWeight rows 19477)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt missing cut) rows/(1-directedRootTailLoss)) < 2)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249)
    (chargeHighExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh19477Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_high19477_excludes_with_profile_sized
    (iMax:=20) (jCount:=9) (tail:=1/(1-directedRootTailLoss))
    cutMin checked slotCap cap1459 cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap46687 cap127849
    cap126949 cap163819 cap19477 cap389539 link29179 link46687 link127849 link126949 link163819 link2557
    link2539 link9739 link19477 (by decide) (by decide) directedRootTailFactor_legacy_le minimum ?_ prime
    balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
    source2539 source8191 source19477 mp m2 m5 absent charge1249 chargeHighExtra
  simpa only [directedRootRectangleAt,div_eq_mul_inv,one_div,one_mul] using gap

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes_with {a e missing cut : ℕ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainHigh19477Special (oddFourHigh1459Edge missing) rows = true)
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
    (cap19477 : (389540/389538:ℚ)≤profileWeight rows 19477)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt missing cut) rows/(1-directedRootTailLoss)) < 2)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge1249 : ∀ p∈P, 1249∣p+1 → 24979≤p → abundance p*profileWeight rows p≤profileWeight rows 1249) : False := by
  apply five_odd_four_deep_chain_high19477_excludes_with_profile cutMin checked slotCap cap1459 cap2557 cap2539
    cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949 cap163819 cap19477 cap389539
    link29179 link46687 link127849 link126949 link163819 link2557 link2539 link9739 link19477 gap
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent
  · exact charge1249
  · intro _ _ _ _ yes no _
    exact (no yes).elim

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high19477_excludes {a e missing cut : ℕ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainHigh19477Special (oddFourHigh1459Edge missing) rows = true)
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
    (cap19477 : (389540/389538:ℚ)≤profileWeight rows 19477)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt missing cut) rows/(1-directedRootTailLoss)) < 2)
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
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  apply five_odd_four_deep_chain_high19477_excludes_with cutMin checked slotCap cap1459 cap2557 cap2539
    cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949 cap163819 cap19477 cap389539
    link29179 link46687 link127849 link126949 link163819 link2557 link2539 link9739 link19477 gap
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent
  intro p _ _ lo
  exact directed_profile_charge_at checked (by decide) lo
      ((show terminalFactor 24979≤24980/24978 by norm_num [terminalFactor]).trans cap1249)

end Erdos1052.ForcedCore
