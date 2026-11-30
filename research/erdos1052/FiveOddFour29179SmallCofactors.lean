import research.erdos1052.FiveOddFour29179RequiredSupport

/-! Occupied shifts restrict the prime divisors of small ordinary supplier cofactors. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour29179OccupiedSlots : List (ℕ × ℕ) :=
  [(7,13),(13,103),(19,37),(31,61),(37,73),(61,487),(73,1459),(79,157),(103,823),
   (127,2539),(157,313),(199,397),(397,12703),(487,9739),(499,997),(823,41149),
   (1249,24979),(1279,2557),(1459,29179),(1999,15991),(9739,19477),
   (15991,31981),(24979,49957),(31249,62497),(51199,102397)]

def oddFour29179UnoccupiedCofactorPrimes : Finset ℕ :=
  {997,2539,2557,4999,5119,8191,12703,12799}

def oddFour29179SmallCofactors : Finset ℕ :=
  {2,8,20,32,50,80,128,200,320,500,512,800,1250,1280}

set_option maxRecDepth 16000 in
private theorem occupied_slot_data : ∀ x∈oddFour29179OccupiedSlots,
    x.2∈oddFour29179RequiredSupport ∧ x.1∣x.2+1 ∧
    ∀ ell∈(x.2+1).primeFactors, ell=2 ∨ ell=5 ∨ ell=x.1 := by decide +kernel

theorem five_odd_four_29179_occupied_shift {a e d s r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (required : oddFour29179RequiredSupport⊆P) (slot : (d,s)∈oddFour29179OccupiedSlots)
    (dp : d.Prime) (d2 : d≠2) (d5 : d≠5) (mem : r∈P) (divides : d∣r+1) : r=s := by
  obtain ⟨st,sd,_⟩ := occupied_slot_data (d,s) slot
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  exact unique d dp d2 (by simpa using d5) r mem s (required st) divides sd

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_cofactor_prime_divisors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P)
    (qp : q.Prime) (qmin : 997≤q) (shift : r+1=q*k) (res : k%6=2) (small : k<30986) :
    ∀ d∈k.primeFactors, d=2 ∨ d=5 ∨ d∈oddFour29179UnoccupiedCofactorPrimes ∧ d≠q := by
  intro d factor
  by_cases d2 : d=2
  · exact Or.inl d2
  by_cases d5 : d=5
  · exact Or.inr (Or.inl d5)
  obtain ⟨dp,dk,_⟩ := Nat.mem_primeFactors.mp factor
  have even : 2∣k := ⟨k/2,by omega⟩
  have dn2 : ¬d∣2 := fun div => d2 ((Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp div)
  have double := (dp.coprime_iff_not_dvd.mpr dn2).mul_dvd_of_dvd_of_dvd dk even
  have twiceBound := Nat.le_of_dvd (show 0<k by omega) double
  have divides : d∣r+1 := by rw [shift]; exact dk.mul_left q
  have d3 : d≠3 := by
    rintro rfl
    exact no2mod3 r mem (by omega)
  have d313 : d≠313 := by
    rintro rfl
    exact no313 r mem divides
  obtain ⟨close,_,_,_,_,square,_,_⟩ := facts prime (hK5 e) balance
  have ordinary : d∉({5}:Finset ℕ) := by simpa using d5
  have notQ : d≠q := by
    rintro rfl
    apply square d dp d2 ordinary r mem
    rw [shift]
    exact mul_dvd_mul (dvd_refl d) dk
  have dmem := close d dp d2 ordinary r mem divides
  have known := five_odd_four_29179_small_prime_is_required prime balance required dmem (by omega)
  have split : ∀ p∈oddFour29179RequiredSupport, p≤15492 → p≠3 → p≠313 →
      p∈oddFour29179UnoccupiedCofactorPrimes ∨ p∈oddFour29179OccupiedSlots.map Prod.fst := by decide +kernel
  rcases split d known (by omega) d3 d313 with free|occupied
  · exact Or.inr (Or.inr ⟨free,notQ⟩)
  obtain ⟨⟨d',s⟩,hs,eq⟩ := List.mem_map.mp occupied
  dsimp at eq
  subst d'
  have allSmall := (occupied_slot_data (d,s) hs).2.2
  have equal := five_odd_four_29179_occupied_shift prime balance required hs dp d2 d5 mem divides
  have qs : q∣s+1 := equal ▸ (show q∣r+1 from ⟨k,shift⟩)
  rcases allSmall q (Nat.mem_primeFactors.mpr ⟨qp,qs,by omega⟩) with h|h|h
  · omega
  · omega
  · exact (notQ h.symm).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_small_cofactors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P)
    (qp : q.Prime) (qmin : 997≤q) (shift : r+1=q*k) (res : k%6=2) (small : k<1994) :
    k∈oddFour29179SmallCofactors := by
  have factors := five_odd_four_29179_cofactor_prime_divisors prime balance no2mod3 no313
    required mem qp qmin shift res (small.trans (by decide : 1994<30986))
  have even : 2∣k := ⟨k/2,by omega⟩
  have noOther (d : ℕ) (factor : d∈k.primeFactors) : d=2 ∨ d=5 := by
    rcases factors d factor with h|h|⟨extra,_⟩
    · exact Or.inl h
    · exact Or.inr h
    have floor : ∀ p∈oddFour29179UnoccupiedCofactorPrimes, 997≤p := by decide +kernel
    have low := floor d extra
    obtain ⟨dp,dk,_⟩ := Nat.mem_primeFactors.mp factor
    have dn2 : ¬d∣2 := fun div => by
      have := (Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp div
      omega
    have double := (dp.coprime_iff_not_dvd.mpr dn2).mul_dvd_of_dvd_of_dvd dk even
    have le := Nat.le_of_dvd (show 0<k by omega) double
    omega
  have table : ∀ j : Fin 1994, j.val%6=2 → (∀ d∈j.val.primeFactors, d=2 ∨ d=5) →
      j.val∈oddFour29179SmallCofactors := by decide +kernel
  exact table ⟨k,small⟩ res noOther

private theorem supplier_cases_from_29179_cofactors {a e r q threshold : ℕ}
    {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P)
    (qp : q.Prime) (qmin : 997≤q) (qres : q%6=1) (divides : q∣r+1) (cut : threshold≤1994)
    (table : ∀ k∈oddFour29179SmallCofactors, k<threshold →
      k∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives.image (fun k => q*k-1) ∨ q*threshold-1≤r := by
  have lower := Nat.le_of_dvd (show 0<r+1 by omega) divides
  obtain ⟨k,shift⟩ := divides
  have rem := cofactor_mod_six (prime r mem).1 (by omega) (no2mod3 r mem) qres shift
  have formula : q*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  by_cases small : k<threshold
  · have entry := five_odd_four_29179_small_cofactors prime balance no2mod3 no313 required mem
      qp qmin shift rem (small.trans_le cut)
    rcases table k entry small with hit|⟨d,_,low,high,div⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨k,hit,formula⟩)
    · have impossible := (Nat.dvd_prime (formula ▸ (prime r mem).1)).mp div
      omega
  · exact Or.inr (formula ▸ Nat.sub_le_sub_right (Nat.mul_le_mul_left q (by omega : threshold≤k)) 1)

theorem five_odd_four_29179_4999_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P) (divides : 4999∣r+1) :
    9968005≤r := by
  have table : ∀ k∈oddFour29179SmallCofactors, k<1994 →
      k∈(∅:Finset ℕ) ∨ ∃ d∈({7,11,13,17,19,31,83,347,743}:Finset ℕ),
        1<d ∧ d<4999*k-1 ∧ d∣4999*k-1 := by decide +kernel
  simpa using supplier_cases_from_29179_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 4999) (by decide) (by decide) divides le_rfl table

theorem five_odd_four_29179_12703_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P) (divides : 12703∣r+1) :
    r=635149 ∨ 15878749≤r := by
  have table : ∀ k∈oddFour29179SmallCofactors, k<1250 →
      k∈({50}:Finset ℕ) ∨ ∃ d∈({5,7,13,17,19,29,151,191}:Finset ℕ),
        1<d ∧ d<12703*k-1 ∧ d∣12703*k-1 := by decide +kernel
  simpa using supplier_cases_from_29179_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 12703) (by decide) (by decide) divides (by decide) table

theorem five_odd_four_29179_12799_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P) (divides : 12799∣r+1) :
    r=639949 ∨ 16382719≤r := by
  have table : ∀ k∈oddFour29179SmallCofactors, k<1280 →
      k∈({50}:Finset ℕ) ∨ ∃ d∈({7,11,13,17,29,43,71,73,109,503}:Finset ℕ),
        1<d ∧ d<12799*k-1 ∧ d∣12799*k-1 := by decide +kernel
  simpa using supplier_cases_from_29179_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 12799) (by decide) (by decide) divides (by decide) table

theorem five_odd_four_29179_supplier_cases_with_required_support {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P) (divides : 29179∣r+1) :
    r=14939647 ∨ 58182925≤r := by
  have table : ∀ k∈oddFour29179SmallCofactors, k<1994 →
      k∈({512}:Finset ℕ) ∨ ∃ d∈({7,11,13,17,23,31,61,353,461}:Finset ℕ),
        1<d ∧ d<29179*k-1 ∧ d∣29179*k-1 := by decide +kernel
  simpa using supplier_cases_from_29179_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 29179) (by decide) (by decide) divides le_rfl table

theorem five_odd_four_29179_81919_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P) (divides : 81919∣r+1) :
    r=655351 ∨ 163346485≤r := by
  have table : ∀ k∈oddFour29179SmallCofactors, k<1994 →
      k∈({8}:Finset ℕ) ∨ ∃ d∈({7,11,13,19,61,101,109,127,1229,1303}:Finset ℕ),
        1<d ∧ d<81919*k-1 ∧ d∣81919*k-1 := by decide +kernel
  simpa using supplier_cases_from_29179_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 81919) (by decide) (by decide) divides le_rfl table

end Erdos1052.ForcedCore
