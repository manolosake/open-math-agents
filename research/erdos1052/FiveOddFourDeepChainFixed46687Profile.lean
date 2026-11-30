import research.erdos1052.FiveOddFourDeepChainWithout933739Supplier
import research.erdos1052.FiveOddFour5839BinarySize

/-! The weighted profile when 46687 supplies 1459 and 933739 is its supplier. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourDeepChainFixed46687Special : Finset ℕ :=
  oddFourDeepChainHigh1999Special ∪ {31249,62497,1249939,31981,15991,623263,255847,9999511,2497849,933739,1867477,3734953}

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_fixed46687_excludes_with_supplier_charges {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (cap19477 : (12192602/12192600:ℚ)≤profileWeight rows 19477)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (cap49957 : (25577984/25577982:ℚ)≤profileWeight rows 49957)
    (cap623263 : (4986104/4986102:ℚ)≤profileWeight rows 623263)
    (cap62497 : (4999760/4999758:ℚ)≤profileWeight rows 62497)
    (cap1249939 : (182491094/182491092:ℚ)≤profileWeight rows 1249939)
    (cap9999511 : (319984352/319984350:ℚ)≤profileWeight rows 9999511)
    (cap2497849 : (304737578/304737576:ℚ)≤profileWeight rows 2497849)
    (cap933739 : (7469912/7469910:ℚ)≤profileWeight rows 933739)
    (cap1867477 : (474339158/474339156:ℚ)≤profileWeight rows 1867477)
    (cap3734953 : (29879624/29879622:ℚ)≤profileWeight rows 3734953)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
    (link15991 : abundance 15991*profileWeight rows 15991≤profileWeight rows 1999)
    (link31981 : abundance 31981*profileWeight rows 31981≤profileWeight rows 15991)
    (link49957 : abundance 49957*profileWeight rows 49957≤profileWeight rows 24979)
    (link389539 : abundance 389539*profileWeight rows 389539≤profileWeight rows 19477)
    (link623263 : abundance 623263*profileWeight rows 623263≤profileWeight rows 19477)
    (link62497 : abundance 62497*profileWeight rows 62497≤profileWeight rows 31249)
    (link1249939 : abundance 1249939*profileWeight rows 1249939≤profileWeight rows 62497)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link255847 : abundance 255847*profileWeight rows 255847≤profileWeight rows 31981)
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link933739 : abundance 933739*profileWeight rows 933739≤profileWeight rows 46687)
    (link1867477 : abundance 1867477*profileWeight rows 1867477≤profileWeight rows 933739)
    (link3734953 : abundance 3734953*profileWeight rows 3734953≤profileWeight rows 1867477)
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
    (p46687 : 46687∈P)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge255847 : ∀ p∈P, 255847∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 255847)
    (chargeOther : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainFixed46687Special → q∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have source1459' : ∃ p∈P,1459∣p+1 ∧ 29179≤p := ⟨46687,p46687,by decide,by decide⟩
  have exact24979 := (five_odd_four_24979_supplied_by_49957_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459' source2557 source2539 source8191 source19477).2
  obtain ⟨_,exact1999⟩ := five_odd_four_1999_supplied_by_15991_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459' source2557 source2539 source8191 source19477
  obtain ⟨_,exact15991⟩ := five_odd_four_15991_supplied_by_31981_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459' source2557 source2539 source8191 source19477
  obtain ⟨_,exact31981⟩ := five_odd_four_31981_supplied_by_255847_at_46687
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    p46687 source2557 source2539 source8191 source19477
  have exact31249 := (five_odd_four_31249_supplied_by_62497_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459' source2557 source2539 source8191 source19477).2.1
  obtain ⟨_,exact46687⟩ := five_odd_four_46687_supplied_by_933739_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    p46687 source2557 source2539 source8191 source19477
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  apply five_odd_four_deep_chain_high1999_excludes_with_supplier_charges_sized cutMin checked slotCap cap2557 cap2539
    supplierCharges cap29179 cap126949 cap163819 cap389539
    link127849 link126949 link2557 link2539 link9739 link19477 link24979 iMin jMin tailBound aLower gap
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459'
    source2557 source2539 source8191 source19477 mp m2 m5 absent
  · intro p hp dp
    rw [exact46687 p hp dp]
    exact link933739
  · intro p hp dp _
    rw [unique 1459 (prime _ p1459).1 (by decide) (by decide) p hp 46687 p46687 dp (by decide)]
    exact link46687
  · intro p hp hq dp
    obtain ⟨r,hr,dr,lr⟩ := five_odd_four_49957_needs_supplier prime balance odd fourDvd no2mod3 core hq
    have lower : 2497849≤p := by
      rwa [unique 49957 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
    rcases five_odd_four_49957_refined_supplier_cases prime balance no2mod3 core hp dp lower with rfl|large
    · exact link2497849
    · exact directed_profile_charge_at checked (by decide) large
        ((show terminalFactor 25577983≤25577984/25577982 by norm_num [terminalFactor]).trans cap49957)
  · intro p hp dp lo
    rcases five_odd_four_19477_refined_high_supplier_cases prime balance no2mod3 core hp dp lo with rfl|large
    · exact link389539
    · rcases five_odd_four_19477_next_supplier_cases prime balance no2mod3 core hp dp large with rfl|further
      · exact link623263
      · exact directed_profile_charge_at checked (by decide) further
          ((show terminalFactor 12192601≤12192602/12192600 by norm_num [terminalFactor]).trans cap19477)
  · intro p hp _ dp
    rw [exact24979 p hp dp]
    exact link49957
  · intro p hp dp
    rw [exact1999 p hp dp]
    exact link15991
  · intro p hp q hq sq notBase div
    have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases prior : q∈oddFourDeepChainFixed46687Special
    swap
    · exact chargeOther p hp q hq sq prior dp
    rcases Finset.mem_union.mp prior with base|added
    · exact (notBase base).elim
    simp only [Finset.mem_insert,Finset.mem_singleton] at added
    rcases added with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [exact31249 p hp dp]
      exact link62497
    · obtain ⟨r,hr,dr,cases⟩ := five_odd_four_62497_supplier_cases prime balance four no2mod3 core hq
      have eq := unique 62497 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr
      rw [←eq] at cases
      rcases cases with rfl|large
      · exact link1249939
      · exact directed_profile_charge_at checked (by decide) large
          ((show terminalFactor 4999759≤4999760/4999758 by norm_num [terminalFactor]).trans cap62497)
    · have lower := five_odd_four_1249939_supplier_floor prime balance no2mod3 core hp dp
      rcases five_odd_four_1249939_refined_supplier_cases prime balance no2mod3 core hp dp lower with rfl|large
      · exact link9999511
      · exact directed_profile_charge_at checked (by decide) large
          ((show terminalFactor 182491093≤182491094/182491092 by norm_num [terminalFactor]).trans cap1249939)
    · rw [exact31981 p hp dp]
      exact link255847
    · rw [exact15991 p hp dp]
      exact link31981
    · have lower := five_odd_four_623263_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 4986103≤4986104/4986102 by norm_num [terminalFactor]).trans cap623263)

    · exact charge255847 p hp dp
    · have lower := five_odd_four_9999511_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 319984351≤319984352/319984350 by norm_num [terminalFactor]).trans cap9999511)
    · have lower := five_odd_four_2497849_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 304737577≤304737578/304737576 by norm_num [terminalFactor]).trans cap2497849)
    · obtain ⟨r,hr,dr,cases⟩ := five_odd_four_933739_supplier_cases prime balance a3 fourDvd no2mod3 core hq
      rw [←unique 933739 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr] at cases
      rcases cases with rfl|large
      · exact link1867477
      · exact directed_profile_charge_at checked (by decide) large
          ((show terminalFactor 7469911≤7469912/7469910 by norm_num [terminalFactor]).trans cap933739)
    · rcases five_odd_four_1867477_supplier_options prime balance no2mod3 core hp dp with rfl|large
      · exact link3734953
      · exact directed_profile_charge_at checked (by decide) large
          ((show terminalFactor 474339157≤474339158/474339156 by norm_num [terminalFactor]).trans cap1867477)
    · have lower := five_odd_four_3734953_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 29879623≤29879624/29879622 by norm_num [terminalFactor]).trans cap3734953)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_fixed46687_excludes {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainFixed46687Special (oddFourHigh1459Edge missing) rows = true)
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
    (cap19477 : (12192602/12192600:ℚ)≤profileWeight rows 19477)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (cap49957 : (25577984/25577982:ℚ)≤profileWeight rows 49957)
    (cap255847 : (52704482/52704480:ℚ)≤profileWeight rows 255847)
    (cap623263 : (4986104/4986102:ℚ)≤profileWeight rows 623263)
    (cap62497 : (4999760/4999758:ℚ)≤profileWeight rows 62497)
    (cap1249939 : (182491094/182491092:ℚ)≤profileWeight rows 1249939)
    (cap9999511 : (319984352/319984350:ℚ)≤profileWeight rows 9999511)
    (cap2497849 : (304737578/304737576:ℚ)≤profileWeight rows 2497849)
    (cap933739 : (7469912/7469910:ℚ)≤profileWeight rows 933739)
    (cap1867477 : (474339158/474339156:ℚ)≤profileWeight rows 1867477)
    (cap3734953 : (29879624/29879622:ℚ)≤profileWeight rows 3734953)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
    (link15991 : abundance 15991*profileWeight rows 15991≤profileWeight rows 1999)
    (link31981 : abundance 31981*profileWeight rows 31981≤profileWeight rows 15991)
    (link49957 : abundance 49957*profileWeight rows 49957≤profileWeight rows 24979)
    (link389539 : abundance 389539*profileWeight rows 389539≤profileWeight rows 19477)
    (link623263 : abundance 623263*profileWeight rows 623263≤profileWeight rows 19477)
    (link62497 : abundance 62497*profileWeight rows 62497≤profileWeight rows 31249)
    (link1249939 : abundance 1249939*profileWeight rows 1249939≤profileWeight rows 62497)
    (link46687 : abundance 46687*profileWeight rows 46687≤profileWeight rows 1459)
    (link255847 : abundance 255847*profileWeight rows 255847≤profileWeight rows 31981)
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link933739 : abundance 933739*profileWeight rows 933739≤profileWeight rows 46687)
    (link1867477 : abundance 1867477*profileWeight rows 1867477≤profileWeight rows 933739)
    (link3734953 : abundance 3734953*profileWeight rows 3734953≤profileWeight rows 1867477)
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
    (p46687 : 46687∈P)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  exact five_odd_four_deep_chain_fixed46687_excludes_with_supplier_charges cutMin checked slotCap
    ((show (526742/526740:ℚ)≤3899425/3899394 by norm_num).trans cap2557) cap2539
    (oddFourDeepChainSupplierCharges_default checked cap8191 cap4999 cap5119 cap127849
      link163819 prime balance no2mod3 core)
    cap29179 cap126949 cap163819 cap19477 cap389539 cap49957 cap623263 cap62497 cap1249939
    cap9999511 cap2497849 cap933739 cap1867477 cap3734953
    link127849 link126949 link2557 link2539 link9739 link19477 link24979 link15991 link31981
    link49957 link389539 link623263 link62497 link1249939 link46687 link255847 link9999511
    link2497849 link933739 link1867477 link3734953 iMin jMin tailBound aLower gap
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    p46687 source2557 source2539 source8191 source19477 mp m2 m5 absent
    (by
      intro p hp div
      have lower := five_odd_four_255847_supplier_floor prime balance no2mod3 core hp div
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 52704481≤52704482/52704480 by norm_num [terminalFactor]).trans cap255847))
    (fun _ _ _ _ mem out _ => (out mem).elim)

end Erdos1052.ForcedCore
