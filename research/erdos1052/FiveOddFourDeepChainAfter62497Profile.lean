import research.erdos1052.FiveOddFourDeepChainFixed31981Supplier
import research.erdos1052.FiveOddFour62497Suppliers

/-! The weighted profile when 62497 supplies 31249 and 24979 has a large supplier. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourDeepChainAfter62497Special : Finset ℕ :=
  oddFourDeepChainHigh1999Special ∪ {31249,62497,1249939,31981,255847,15991,199831,623263}

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_after62497_excludes {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainAfter62497Special (oddFourHigh1459Edge missing) rows = true)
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
    (cap19477 : (12192602/12192600:ℚ)≤profileWeight rows 19477)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (cap49957 : (2497850/2497848:ℚ)≤profileWeight rows 49957)
    (cap255847 : (52704482/52704480:ℚ)≤profileWeight rows 255847)
    (cap31981 : (1023392/1023390:ℚ)≤profileWeight rows 31981)
    (cap24979 : (1998320/1998318:ℚ)≤profileWeight rows 24979)
    (cap199831 : (72338822/72338820:ℚ)≤profileWeight rows 199831)
    (cap623263 : (4986104/4986102:ℚ)≤profileWeight rows 623263)
    (cap62497 : (4999760/4999758:ℚ)≤profileWeight rows 62497)
    (cap1249939 : (9999512/9999510:ℚ)≤profileWeight rows 1249939)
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
    (link15991 : abundance 15991*profileWeight rows 15991≤profileWeight rows 1999)
    (link31981 : abundance 31981*profileWeight rows 31981≤profileWeight rows 15991)
    (link199831 : abundance 199831*profileWeight rows 199831≤profileWeight rows 24979)
    (link389539 : abundance 389539*profileWeight rows 389539≤profileWeight rows 19477)
    (link255847 : abundance 255847*profileWeight rows 255847≤profileWeight rows 31981)
    (link623263 : abundance 623263*profileWeight rows 623263≤profileWeight rows 19477)
    (link62497 : abundance 62497*profileWeight rows 62497≤profileWeight rows 31249)
    (link1249939 : abundance 1249939*profileWeight rows 1249939≤profileWeight rows 62497)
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
    (source24979 : ∃ p∈P,24979∣p+1 ∧ 199831≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  obtain ⟨_,exact1999⟩ := five_odd_four_1999_supplied_by_15991_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477
  obtain ⟨_,exact15991⟩ := five_odd_four_15991_supplied_by_31981_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477
  have exact31249 := (five_odd_four_31249_supplied_by_62497_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477).2.1
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  apply five_odd_four_deep_chain_high1999_excludes_with_suppliers_sized cutMin checked slotCap cap1459 cap2557 cap2539
    cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949 cap163819 cap389539 cap49957
    link29179 link46687 link127849 link126949 link163819 link2557 link2539 link9739 link19477 link24979 iMin jMin tailBound aLower gap
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent
  · intro p hp dp lo
    rcases five_odd_four_19477_refined_high_supplier_cases prime balance no2mod3 core hp dp lo with rfl|large
    · exact link389539
    · rcases five_odd_four_19477_next_supplier_cases prime balance no2mod3 core hp dp large with rfl|further
      · exact link623263
      · exact directed_profile_charge_at checked (by decide) further
          ((show terminalFactor 12192601≤12192602/12192600 by norm_num [terminalFactor]).trans cap19477)
  · intro p hp hq dp
    obtain ⟨r,hr,dr,lr⟩ := source24979
    have lower : 199831≤p := by
      rwa [unique 24979 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
    rcases five_odd_four_24979_refined_high_supplier_cases prime balance no2mod3 core hp dp lower with rfl|large
    · exact link199831
    · exact directed_profile_charge_at checked (by decide) large
        ((show terminalFactor 1998319≤1998320/1998318 by norm_num [terminalFactor]).trans cap24979)
  · intro p hp dp
    rw [exact1999 p hp dp]
    exact link15991
  · intro p hp q hq sq notBase div
    have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    rcases Finset.mem_union.mp sq with base|added
    · exact (notBase base).elim
    simp only [Finset.mem_insert,Finset.mem_singleton] at added
    rcases added with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 9999511≤9999512/9999510 by norm_num [terminalFactor]).trans cap1249939)
    · obtain ⟨r,hr,dr,lr⟩ := five_odd_four_31981_needs_supplier prime balance odd no2mod3 core fourDvd hq
      have lower : 255847≤p := by
        rwa [unique 31981 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
      rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp dp lower with rfl|large
      · exact link255847
      · exact directed_profile_charge_at checked (by decide) large
          ((show terminalFactor 1023391≤1023392/1023390 by norm_num [terminalFactor]).trans cap31981)
    · have lower := five_odd_four_255847_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 52704481≤52704482/52704480 by norm_num [terminalFactor]).trans cap255847)
    · rw [exact15991 p hp dp]
      exact link31981
    · obtain ⟨r,hr,dr,lr⟩ := five_odd_four_199831_needs_supplier prime balance fourDvd no2mod3 core hq
      have lower : 72338821≤p := by
        rwa [unique 199831 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 72338821≤72338822/72338820 by norm_num [terminalFactor]).trans cap199831)
    · have lower := five_odd_four_623263_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 4986103≤4986104/4986102 by norm_num [terminalFactor]).trans cap623263)

end Erdos1052.ForcedCore
