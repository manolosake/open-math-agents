import research.erdos1052.FiveOddFourDeepChainHigh1249Supplier
import research.erdos1052.FiveOddFour24979Suppliers

/-! The weighted profile when 1999 and 19477 have large simple suppliers. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourDeepChainHigh1999Special : Finset ℕ :=
  insert 1999 (insert 24979 (insert 49957 oddFourDeepChainHigh19477Special))

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_2539_charge_and_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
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
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge49957 : ∀ p∈P, 49957∈P → 49957∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows 49957)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have exact1249 := (five_odd_four_1249_supplied_by_24979_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477).2
  apply five_odd_four_deep_chain_high19477_excludes_with_2539_charge_and_root_bound cutMin checked slotCap cap2557 charge2539
    supplierCharges cap126949 cap163819 cap389539
    link127849 link2557 link2539 link9739 link19477 iMin jMin tailBound aLower rootBound
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent charge46687 charge1459
  · intro p hp dp _
    rw [exact1249 p hp dp]
    exact link24979
  · exact charge19477
  · intro p hp q hq sq notBase div
    have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases previous : q∈oddFourDeepChainHigh1999Special
    swap
    · exact charge1999Extra p hp q hq sq previous div
    simp only [oddFourDeepChainHigh1999Special,Finset.mem_insert] at previous
    rcases previous with rfl|rfl|rfl|base
    · exact charge1999 p hp dp
    · exact charge24979 p hp hq dp
    · exact charge49957 p hp hq dp
    · exact (notBase base).elim

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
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
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge49957 : ∀ p∈P, 49957∈P → 49957∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows 49957)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have charge2539 := five_odd_four_deep_chain_default_2539_charge checked cap2539 link126949
    prime balance no2mod3 core
  exact five_odd_four_deep_chain_high1999_excludes_with_2539_charge_and_root_bound
    cutMin checked slotCap cap2557 charge2539 supplierCharges cap126949 cap163819 cap389539
    link127849 link2557 link2539 link9739 link19477 link24979 iMin jMin tailBound aLower rootBound
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent charge46687 charge1459
    charge49957 charge19477 charge24979 charge1999 charge1999Extra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_conditional_127849_link {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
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
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge49957 : ∀ p∈P, 49957∈P → 49957∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows 49957)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_high1999_excludes_with_root_bound
    cutMin checked slotCap cap2557 cap2539 supplierCharges cap126949 cap163819 cap389539 link127849
    link126949 link2557 link2539 link9739 link19477 link24979 iMin jMin tailBound aLower
    ⟨oddFourHigh1459KeepAt missing cut,fun _ _ h => h,gap⟩ prime balance odd a3 no2mod3 minimum emin four
    core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 mp
    m2 m5 absent charge46687 charge1459 charge49957 charge19477 charge24979 charge1999 charge1999Extra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_supplier_charges_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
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
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge49957 : ∀ p∈P, 49957∈P → 49957∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows 49957)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_high1999_excludes_with_conditional_127849_link
    cutMin checked slotCap cap2557 cap2539 supplierCharges cap126949 cap163819 cap389539 (fun _ =>
    link127849) link126949 link2557 link2539 link9739 link19477 link24979 iMin jMin tailBound aLower gap
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent charge46687 charge1459 charge49957
    charge19477 charge24979 charge1999 charge1999Extra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_46687_charge_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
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
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge49957 : ∀ p∈P, 49957∈P → 49957∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows 49957)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_high1999_excludes_with_supplier_charges_sized cutMin checked slotCap
    ((show (526742/526740:ℚ)≤3899425/3899394 by norm_num).trans cap2557) cap2539
    (oddFourDeepChainSupplierCharges_default checked cap8191 cap4999 cap5119 cap127849 cap29179
      link163819 prime balance no2mod3 core)
    cap126949 cap163819 cap389539 link127849 link126949 link2557 link2539 link9739 link19477 link24979
    iMin jMin tailBound aLower gap prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    mp m2 m5 absent charge46687 charge1459 charge49957 charge19477 charge24979 charge1999 charge1999Extra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_49957_charge_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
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
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge49957 : ∀ p∈P, 49957∈P → 49957∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows 49957)
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_high1999_excludes_with_46687_charge_sized
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap127849 cap126949 cap163819
    cap389539 link127849 link126949 link163819 link2557 link2539 link9739 link19477 link24979 iMin jMin
    tailBound aLower gap prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127
    source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent ?_ charge1459
    charge49957 charge19477 charge24979 charge1999 charge1999Extra
  intro p hp dp
  have lower := five_odd_four_46687_supplier_floor prime balance no2mod3 core hp dp
  exact directed_profile_charge_at checked (by decide) lower
    ((show terminalFactor 933739≤933740/933738 by norm_num [terminalFactor]).trans cap46687)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_1459_charge_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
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
    (cap49957 : (2497850/2497848:ℚ)≤profileWeight rows 49957)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine five_odd_four_deep_chain_high1999_excludes_with_49957_charge_sized
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949
    cap163819 cap389539 link127849 link126949 link163819 link2557 link2539 link9739 link19477 link24979 iMin
    jMin tailBound aLower gap prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127
    source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent charge1459 ?_
    charge19477 charge24979 charge1999 charge1999Extra
  intro p hp hq dp
  obtain ⟨r,hr,dr,lr⟩ := five_odd_four_49957_needs_supplier
    prime balance odd fourDvd no2mod3 core hq
  have lower : 2497849≤p := by
    rwa [unique 49957 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
  exact directed_profile_charge_at checked (by decide) lower
    ((show terminalFactor 2497849≤2497850/2497848 by norm_num [terminalFactor]).trans cap49957)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_suppliers_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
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
    (cap49957 : (2497850/2497848:ℚ)≤profileWeight rows 49957)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge19477 : ∀ p∈P, 19477∣p+1 → 389539≤p →
      abundance p*profileWeight rows p≤profileWeight rows 19477)
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_high1999_excludes_with_1459_charge_sized
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949
    cap163819 cap389539 cap49957 link127849 link126949 link163819 link2557 link2539 link9739 link19477
    link24979 iMin jMin tailBound aLower gap prime balance odd a3 no2mod3 minimum emin four core no313 p997
    p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent ?_
    charge19477 charge24979 charge1999 charge1999Extra
  exact five_odd_four_deep_chain_charge_1459 checked cap1459 link29179 link46687 prime balance no2mod3 core

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_charges_sized {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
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
    (cap49957 : (2497850/2497848:ℚ)≤profileWeight rows 49957)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_high1999_excludes_with_suppliers_sized
    cutMin checked slotCap cap1459 cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap46687 cap127849
    cap126949 cap163819 cap389539 cap49957 link29179 link46687 link127849 link126949 link163819 link2557
    link2539 link9739 link19477 link24979 iMin jMin tailBound aLower gap prime balance odd a3 no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 mp m2 m5 absent ?_ charge24979 charge1999 charge1999Extra
  intro p _ _ lo
  exact directed_profile_charge_at checked (by decide) lo
    ((show terminalFactor 389539≤389540/389538 by norm_num [terminalFactor]).trans cap19477)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with_charges {a e missing cut : ℕ} {P : Finset ℕ}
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
    (cap49957 : (2497850/2497848:ℚ)≤profileWeight rows 49957)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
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
    (charge24979 : ∀ p∈P, 24979∈P → 24979∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 24979)
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  refine five_odd_four_deep_chain_high1999_excludes_with_charges_sized
    (iMax:=20) (jCount:=9) (tail:=1/(1-directedRootTailLoss))
    cutMin checked slotCap cap1459 cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap46687 cap127849
    cap126949 cap163819 cap19477 cap389539 cap49957 link29179 link46687 link127849 link126949 link163819
    link2557 link2539 link9739 link19477 link24979 (by decide) (by decide) directedRootTailFactor_legacy_le
    minimum ?_ prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent charge24979 charge1999
    charge1999Extra
  simpa only [directedRootRectangleAt,div_eq_mul_inv,one_div,one_mul] using gap

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes_with {a e missing cut : ℕ} {P : Finset ℕ}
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
    (cap24979 : (199832/199830:ℚ)≤profileWeight rows 24979)
    (cap49957 : (2497850/2497848:ℚ)≤profileWeight rows 49957)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
    (link49957 : abundance 49957*profileWeight rows 49957≤profileWeight rows 24979)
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
    (charge1999 : ∀ p∈P, 1999∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 1999)
    (charge1999Extra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainHigh1999Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  apply five_odd_four_deep_chain_high1999_excludes_with_charges cutMin checked slotCap cap1459 cap2557 cap2539
    cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949 cap163819 cap19477 cap389539 cap49957
    link29179 link46687 link127849 link126949 link163819 link2557 link2539 link9739 link19477 link24979 gap
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent
  · intro p hp hq dp
    obtain ⟨r,hr,dr,cases⟩ := five_odd_four_24979_supplier_cases
      prime balance a3 fourDvd no2mod3 core hq
    have eq := unique 24979 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr
    rw [←eq] at cases
    rcases cases with rfl|large
    · exact link49957
    · exact directed_profile_charge_at checked (by decide) large
        ((show terminalFactor 199831≤199832/199830 by norm_num [terminalFactor]).trans cap24979)
  · exact charge1999
  · exact charge1999Extra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high1999_excludes {a e missing cut : ℕ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainHigh1999Special (oddFourHigh1459Edge missing) rows = true)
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
    (cap1999 : (39980/39978:ℚ)≤profileWeight rows 1999)
    (cap24979 : (199832/199830:ℚ)≤profileWeight rows 24979)
    (cap49957 : (2497850/2497848:ℚ)≤profileWeight rows 49957)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
    (link49957 : abundance 49957*profileWeight rows 49957≤profileWeight rows 24979)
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
    (source1999 : ∃ p∈P,1999∣p+1 ∧ 39979≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  have p1999 := five_odd_four_997_forces_1999_with_large_1459_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  apply five_odd_four_deep_chain_high1999_excludes_with cutMin checked slotCap cap1459 cap2557 cap2539
    cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949 cap163819 cap19477 cap389539 cap24979 cap49957
    link29179 link46687 link127849 link126949 link163819 link2557 link2539 link9739 link19477 link24979 link49957 gap
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent
  · intro p hp dp
    obtain ⟨r,hr,dr,lr⟩ := source1999
    have lower : 39979≤p := by
      rwa [unique 1999 (prime _ p1999).1 (by decide) (by decide) p hp r hr dp dr]
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 39979≤39980/39978 by norm_num [terminalFactor]).trans cap1999)
  · intro _ _ _ _ yes no _
    exact (no yes).elim

end Erdos1052.ForcedCore
