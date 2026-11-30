import research.erdos1052.FiveOddFourDeepChainFixed46687Profile
import research.erdos1052.FiveOddFourRefinedLargeSuppliers

/-! Refined supplier charges that exclude the 46687 branch. -/

namespace Erdos1052.ForcedCore

def oddFourDeepChainRefinedSupplierPrimes : Finset ℕ := {262111,524221,2620927,5408917}

def oddFourDeepChainClosure46687Special : Finset ℕ :=
  oddFourDeepChainFixed46687Special ∪ oddFourDeepChainRefinedSupplierPrimes

theorem five_odd_four_refined_supplier_charges {a e missing : ℕ} {P special : Finset ℕ}
    {rows : List ParentWeight}
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (cap8191 : (1048448/1048446:ℚ)≤profileWeight rows 8191)
    (cap4999 : (6008798/6008796:ℚ)≤profileWeight rows 4999)
    (cap5119 : (4095200/4095198:ℚ)≤profileWeight rows 5119)
    (cap127849 : (40911680/40911678:ℚ)≤profileWeight rows 127849)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link262111 : abundance 262111*profileWeight rows 262111≤profileWeight rows 8191)
    (link2620927 : abundance 2620927*profileWeight rows 2620927≤profileWeight rows 5119)
    (link5408917 : abundance 5408917*profileWeight rows 5408917≤profileWeight rows 4999)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1)
    (p487 : 487∈P)
    (charge29179 : ∀ p∈P, 29179∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 29179) :
    OddFourDeepChainSupplierCharges P rows := by
  refine ⟨?_,?_,?_,?_,charge29179⟩
  · intro p hp div lower
    rcases five_odd_four_8191_refined_high_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link163819
    · rcases five_odd_four_8191_after_163819_cases prime balance no2mod3 core hp div large with rfl|tail
      · exact link262111
      · exact directed_profile_charge_at checked (by decide) tail
          ((show terminalFactor 1048447≤1048448/1048446 by norm_num [terminalFactor]).trans cap8191)
  · intro p hp div lower
    rcases five_odd_four_4999_after_5408917_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link5408917
    · exact directed_profile_charge_at checked (by decide) large
        ((show terminalFactor 6008797≤6008798/6008796 by norm_num [terminalFactor]).trans cap4999)
  · intro p hp div lower
    rcases five_odd_four_5119_after_2620927_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link2620927
    · rcases five_odd_four_5119_after_3204493_cases prime balance no2mod3 core hp div large with rfl|tail
      · exact (no313 _ hp (by decide)).elim
      · exact directed_profile_charge_at checked (by decide) tail
          ((show terminalFactor 4095199≤4095200/4095198 by norm_num [terminalFactor]).trans cap5119)
  · intro p hp div
    have lower := five_odd_four_127849_supplier_floor_after_487 prime balance no2mod3 core hp p487 div
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 40911679≤40911680/40911678 by norm_num [terminalFactor]).trans cap127849)

theorem five_odd_four_refined_supplier_extra_charge {a e missing : ℕ} {P special : Finset ℕ}
    {rows : List ParentWeight}
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
    (link524221 : 524221∈P → abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) {p q : ℕ} (hp : p∈P)
    (added : q∈oddFourDeepChainRefinedSupplierPrimes) (div : q∣p+1) :
    abundance p*profileWeight rows p≤profileWeight rows q := by
  simp only [oddFourDeepChainRefinedSupplierPrimes,Finset.mem_insert,Finset.mem_singleton] at added
  rcases added with rfl|rfl|rfl|rfl
  · rcases five_odd_four_262111_supplier_cases prime balance no2mod3 core hp div with rfl|large
    · exact link524221 hp
    · exact directed_profile_charge_at checked (by decide) large
        ((show terminalFactor 13105549≤13105550/13105548 by norm_num [terminalFactor]).trans cap262111)
  · have lower := five_odd_four_524221_supplier_floor prime balance no2mod3 core hp div
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 16775071≤16775072/16775070 by norm_num [terminalFactor]).trans cap524221)
  · have lower := five_odd_four_2620927_supplier_floor prime balance no2mod3 core hp div
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 20967415≤20967416/20967414 by norm_num [terminalFactor]).trans cap2620927)
  · have lower := five_odd_four_5408917_supplier_floor prime balance no2mod3 core hp div
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 108178339≤108178340/108178338 by norm_num [terminalFactor]).trans cap5408917)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_46687_excludes {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainClosure46687Special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (1048448/1048446:ℚ)≤profileWeight rows 8191)
    (cap4999 : (6008798/6008796:ℚ)≤profileWeight rows 4999)
    (cap5119 : (4095200/4095198:ℚ)≤profileWeight rows 5119)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (cap127849 : (40911680/40911678:ℚ)≤profileWeight rows 127849)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (cap19477 : (12192602/12192600:ℚ)≤profileWeight rows 19477)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (cap49957 : (25577984/25577982:ℚ)≤profileWeight rows 49957)
    (cap255847 : (92616614/92616612:ℚ)≤profileWeight rows 255847)
    (cap623263 : (4986104/4986102:ℚ)≤profileWeight rows 623263)
    (cap62497 : (4999760/4999758:ℚ)≤profileWeight rows 62497)
    (cap1249939 : (182491094/182491092:ℚ)≤profileWeight rows 1249939)
    (cap9999511 : (319984352/319984350:ℚ)≤profileWeight rows 9999511)
    (cap2497849 : (304737578/304737576:ℚ)≤profileWeight rows 2497849)
    (cap933739 : (7469912/7469910:ℚ)≤profileWeight rows 933739)
    (cap1867477 : (474339158/474339156:ℚ)≤profileWeight rows 1867477)
    (cap3734953 : (29879624/29879622:ℚ)≤profileWeight rows 3734953)
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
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
    (link262111 : abundance 262111*profileWeight rows 262111≤profileWeight rows 8191)
    (link524221 : abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (link2620927 : abundance 2620927*profileWeight rows 2620927≤profileWeight rows 5119)
    (link5408917 : abundance 5408917*profileWeight rows 5408917≤profileWeight rows 4999)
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
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := by
    obtain ⟨p,hp,k,shift,_,lo⟩ := source997
    exact ⟨p,hp,⟨k,shift⟩,lo⟩
  have forced := five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin four core no313
    p997 source997'
  have p487 := (forced 487 (by decide)).1
  have p823 := (forced 823 (by decide)).1
  have supplierCharges := five_odd_four_refined_supplier_charges checked cap8191 cap4999 cap5119 cap127849
    link163819 link262111 link2620927 link5408917 prime balance no2mod3 core no313 p487
    (by
      intro p hp div
      have lower := five_odd_four_29179_supplier_floor prime balance no2mod3 core hp div
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 4260133≤4260134/4260132 by norm_num [terminalFactor]).trans cap29179))
  apply five_odd_four_deep_chain_fixed46687_excludes_with_supplier_charges cutMin checked slotCap
    cap2557 cap2539 supplierCharges cap126949 cap163819 cap19477 cap389539 cap49957 cap623263
    cap62497 cap1249939 cap9999511 cap2497849 cap933739 cap1867477 cap3734953
    link127849 link126949 link2557 link2539 link9739 link19477 link24979 link15991 link31981 link49957
    link389539 link623263 link62497 link1249939 link46687 link255847 link9999511 link2497849
    link933739 link1867477 link3734953 iMin jMin tailBound aLower gap prime balance odd a3 no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 p46687 source2557 source2539 source8191 source19477
    mp m2 m5 absent
  · intro p hp div
    have lower := five_odd_four_255847_supplier_floor_after_823 prime balance no2mod3 core hp p823 div
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 92616613≤92616614/92616612 by norm_num [terminalFactor]).trans cap255847)
  · intro p hp q _ special extra div
    rcases Finset.mem_union.mp special with base|added
    · exact (extra base).elim
    exact five_odd_four_refined_supplier_extra_charge checked cap262111 cap524221 cap2620927 cap5408917
      (fun _ => link524221) prime balance no2mod3 core hp added div

end Erdos1052.ForcedCore
