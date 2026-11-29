import research.erdos1052.FiveOddFourDeepChainHigh15991Supplier

/-! The weighted profile when 24979 and 31249 have large simple suppliers. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourDeepChainHigh24979Special : Finset ℕ :=
  insert 199831 (insert 31249 (insert 31981 (insert 15991 oddFourDeepChainHigh1999Special)))

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_high24979_excludes {a e missing cut : ℕ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainHigh24979Special (oddFourHigh1459Edge missing) rows = true)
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
    (cap24979 : (1998320/1998318:ℚ)≤profileWeight rows 24979)
    (cap31981 : (255848/255846:ℚ)≤profileWeight rows 31981)
    (cap31249 : (2499920/2499918:ℚ)≤profileWeight rows 31249)
    (cap199831 : (72338822/72338820:ℚ)≤profileWeight rows 199831)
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
    (source24979 : ∃ p∈P,24979∣p+1 ∧ 199831≤p)
    (source31249 : ∃ p∈P,31249∣p+1 ∧ 2499919≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  obtain ⟨_,exact1999⟩ := five_odd_four_1999_supplied_by_15991_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477
  obtain ⟨_,exact15991⟩ := five_odd_four_15991_supplied_by_31981_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  apply five_odd_four_deep_chain_high1999_excludes_with_charges cutMin checked slotCap cap1459 cap2557 cap2539
    cap8191 cap4999 cap5119 cap29179 cap46687 cap127849 cap126949 cap163819 cap19477 cap389539 cap49957
    link29179 link46687 link127849 link126949 link163819 link2557 link2539 link9739 link19477 link24979 gap
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent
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
    simp only [oddFourDeepChainHigh24979Special,Finset.mem_insert] at sq
    rcases sq with rfl|rfl|rfl|rfl|base
    · obtain ⟨r,hr,dr,lr⟩ := five_odd_four_199831_needs_supplier prime balance fourDvd no2mod3 core hq
      have lower : 72338821≤p := by
        rwa [unique 199831 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 72338821≤72338822/72338820 by norm_num [terminalFactor]).trans cap199831)
    · obtain ⟨r,hr,dr,lr⟩ := source31249
      have lower : 2499919≤p := by
        rwa [unique 31249 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 2499919≤2499920/2499918 by norm_num [terminalFactor]).trans cap31249)
    · obtain ⟨r,hr,dr,lr⟩ := five_odd_four_31981_needs_supplier
        prime balance odd no2mod3 core fourDvd hq
      have lower : 255847≤p := by
        rwa [unique 31981 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 255847≤255848/255846 by norm_num [terminalFactor]).trans cap31981)
    · rw [exact15991 p hp dp]
      exact link31981
    · exact (notBase base).elim

end Erdos1052.ForcedCore
