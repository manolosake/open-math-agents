import research.erdos1052.FiveOddFourDeepChainAt29179ExteriorPairCertificate
import research.erdos1052.FiveOddFour29179FirstExteriorPrime

/-! At least one of the exterior primes 127849 and 131071 is mandatory. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_has_127849_or_131071 {a e : ℕ} {P : Finset ℕ}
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
    127849∈P ∨ 131071∈P := by
  by_contra absent
  push Not at absent
  exact five_odd_four_29179_excludes_absence_of_127849_and_131071 prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent.1 absent.2

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_least_exterior_prime_is_one_of_three {a e : ℕ} {P : Finset ℕ}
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
    ∃ r∈P \ oddFour29179RequiredSupport,
      (r=126949 ∨ r=127849 ∨ r=131071) ∧ ∀ q∈P \ oddFour29179RequiredSupport, r≤q := by
  obtain ⟨r,mem,choices,least⟩ := five_odd_four_29179_least_exterior_prime prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have forced := five_odd_four_29179_has_127849_or_131071 prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have upper : r≤131071 := by
    rcases forced with h|h
    · have extra : 127849∈P \ oddFour29179RequiredSupport := Finset.mem_sdiff.mpr ⟨h,by decide +kernel⟩
      exact (least _ extra).trans (by decide)
    · exact least _ (Finset.mem_sdiff.mpr ⟨h,by decide +kernel⟩)
  simp only [oddFour29179FirstExteriorChoices,Finset.mem_insert,Finset.mem_singleton] at choices
  exact ⟨r,mem,by omega,least⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_least_exterior_prime_and_supplier {a e : ℕ} {P : Finset ℕ}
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
    ∃ r∈P \ oddFour29179RequiredSupport,
      (∀ q∈P \ oddFour29179RequiredSupport, r≤q) ∧ ∃ s∈P, r∣s+1 ∧
        ((r=126949 ∧ (s=40623679 ∨ 64997887 ≤ s)) ∨
         (r=127849 ∧ (s=40911679 ∨ 255697999 ≤ s)) ∨
         (r=131071 ∧ (s=4194271 ∨ 67108351 ≤ s))) := by
  obtain ⟨r,mem,choice,least⟩ := five_odd_four_29179_least_exterior_prime_is_one_of_three
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have rm := (Finset.mem_sdiff.mp mem).1
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  refine ⟨r,mem,least,?_⟩
  rcases choice with rfl|rfl|rfl
  · obtain ⟨s,hs,div,options⟩ := five_odd_four_29179_126949_needs_medium_supplier
      prime balance no2mod3 no313 odd fourDvd required rm
    exact ⟨s,hs,div,Or.inl ⟨rfl,options⟩⟩
  · obtain ⟨s,hs,div,options⟩ := five_odd_four_29179_127849_needs_medium_supplier
      prime balance no2mod3 no313 odd required rm
    exact ⟨s,hs,div,Or.inr (Or.inl ⟨rfl,options⟩)⟩
  · obtain ⟨s,hs,div,options⟩ := five_odd_four_29179_131071_needs_medium_supplier
      prime balance no2mod3 no313 fourDvd required rm
    exact ⟨s,hs,div,Or.inr (Or.inr ⟨rfl,options⟩)⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_exterior_alternatives {a e : ℕ} {P : Finset ℕ}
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
    131071∈P ∨ (127849∈P ∧ 199999∈P ∧
      ∃ r∈P, 199999∣r+1 ∧ (r=102399487 ∨ 5119574401≤r)) := by
  by_cases mem : 131071∈P
  · exact Or.inl mem
  · have exteriorPair := five_odd_four_29179_has_127849_or_131071 prime balance odd a3 no2mod3
      minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
      source8191 source19477
    have roots := five_odd_four_29179_has_131071_or_199999 prime balance odd a3 no2mod3
      minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
      source8191 source19477
    have root := roots.resolve_left mem
    have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
      four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    have fourDvd : 4∣e := ⟨e/4,by omega⟩
    exact Or.inr ⟨exteriorPair.resolve_right mem,root,
      five_odd_four_29179_199999_needs_medium_supplier prime balance no2mod3 no313 fourDvd required root⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_refined_exterior_alternatives {a e : ℕ} {P : Finset ℕ}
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
    : 131071 ∈ P ∨ (127849 ∈ P ∧ 199999 ∈ P ∧ ∃ q ∈ P, ∃ r ∈ P, q∣r+1 ∧
      ((q=524287 ∧ (r=1048573 ∨ 16777183≤r)) ∨
        (q=799999 ∧ (r=399999499 ∨ 4095994879≤r)))) := by
  by_cases mem : 131071 ∈ P
  · exact Or.inl mem
  · have first := (five_odd_four_29179_exterior_alternatives prime balance odd a3 no2mod3 minimum emin
      four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
      source19477).resolve_left mem
    have next := (five_odd_four_29179_has_131071_or_524287_or_799999 prime balance odd a3 no2mod3
      minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
      source8191 source19477).resolve_left mem
    have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
      four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    have fourDvd : 4∣e := ⟨e/4,by omega⟩
    refine Or.inr ⟨first.1, first.2.1, ?_⟩
    rcases next with h | h
    · obtain ⟨r, hr, divides, alternatives⟩ := five_odd_four_29179_524287_needs_medium_supplier
        prime balance no2mod3 no313 fourDvd required h
      exact ⟨524287, h, r, hr, divides, Or.inl ⟨rfl, alternatives⟩⟩
    · obtain ⟨r, hr, divides, alternatives⟩ := five_odd_four_29179_799999_needs_medium_supplier
        prime balance no2mod3 no313 fourDvd required h
      exact ⟨799999, h, r, hr, divides, Or.inr ⟨rfl, alternatives⟩⟩

end Erdos1052.ForcedCore
