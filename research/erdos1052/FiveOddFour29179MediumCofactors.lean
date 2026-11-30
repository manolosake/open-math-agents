import research.erdos1052.FiveOddFour29179SmallCofactors

/-! Cofactor cases up to 30986 from the occupied shifts in the 29179 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour29179MediumCofactors : Finset ℕ :=
  {2,8,20,32,50,80,128,200,320,500,512,800,1250,1280,1994,2000,2048,3200,5000,5078,5114,
   5120,7976,8000,8192,9998,10238,12500,12800,16382,19940,20000,20312,20456,20480,25406,25598}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem medium_cofactor_of_prime_divisors {k : ℕ} (res : k%6=2) (small : k<30986)
    (allowed : ∀ d∈k.primeFactors, d=2 ∨ d=5 ∨ d∈oddFour29179UnoccupiedCofactorPrimes) :
    k∈oddFour29179MediumCofactors := by
  have kpos : 0<k := by omega
  let evenFree := ordCompl[2] k
  let rest := ordCompl[5] evenFree
  have evenFreePos : 0<evenFree := Nat.ordCompl_pos 2 kpos.ne'
  have restPos : 0<rest := Nat.ordCompl_pos 5 evenFreePos.ne'
  have restDiv : rest∣evenFree := Nat.ordCompl_dvd evenFree 5
  have evenFreeDiv : evenFree∣k := Nat.ordCompl_dvd k 2
  have restSmall : rest<30986 := (Nat.le_of_dvd kpos (restDiv.trans evenFreeDiv)).trans_lt small
  have noTwo : ¬2∣rest := fun hd => Nat.not_dvd_ordCompl Nat.prime_two kpos.ne' (hd.trans restDiv)
  have noFive : ¬5∣rest := Nat.not_dvd_ordCompl Nat.prime_five evenFreePos.ne'
  have residual : rest∈insert 1 oddFour29179UnoccupiedCofactorPrimes := by
    by_cases one : rest=1
    · exact one ▸ Finset.mem_insert_self _ _
    have dp := Nat.minFac_prime one
    have div := Nat.minFac_dvd rest
    have divK := div.trans (restDiv.trans evenFreeDiv)
    have eligible : rest.minFac∈oddFour29179UnoccupiedCofactorPrimes := by
      rcases allowed _ (Nat.mem_primeFactors.mpr ⟨dp,divK,kpos.ne'⟩) with h|h|h
      · exact (noTwo (h ▸ div)).elim
      · exact (noFive (h ▸ div)).elim
      · exact h
    have floor : ∀ d∈oddFour29179UnoccupiedCofactorPrimes, 997≤d := by decide +kernel
    have large := floor _ eligible
    have rp : rest.Prime := by
      by_contra composite
      have sq := Nat.minFac_sq_le_self restPos composite
      have contradiction := (Nat.pow_le_pow_left large 2).trans sq
      omega
    have equal := (Nat.prime_dvd_prime_iff_eq dp rp).mp div
    exact Finset.mem_insert_of_mem (equal ▸ eligible)
  have iBound : k.factorization 2<16 :=
    (Nat.factorization_le_of_le_pow (show k≤(2:ℕ)^15 by omega)).trans_lt (by decide)
  have jBound : evenFree.factorization 5<8 :=
    (Nat.factorization_le_of_le_pow (show evenFree≤(5:ℕ)^7 from
      (Nat.ordCompl_le k 2).trans (by omega))).trans_lt (by decide)
  have formula : 2^(k.factorization 2)*5^(evenFree.factorization 5)*rest=k := by
    rw [mul_assoc,show 5^(evenFree.factorization 5)*rest=evenFree from
      Nat.ordProj_mul_ordCompl_eq_self evenFree 5]
    exact Nat.ordProj_mul_ordCompl_eq_self k 2
  have table : ∀ i : Fin 16, ∀ j : Fin 8, ∀ d∈insert 1 oddFour29179UnoccupiedCofactorPrimes,
      let value := 2^i.val*5^j.val*d
      value%6=2 → value<30986 → value∈oddFour29179MediumCofactors := by decide +kernel
  have check := table ⟨_,iBound⟩ ⟨_,jBound⟩ rest residual
  change (2^(k.factorization 2)*5^(evenFree.factorization 5)*rest)%6=2 →
    2^(k.factorization 2)*5^(evenFree.factorization 5)*rest<30986 →
    2^(k.factorization 2)*5^(evenFree.factorization 5)*rest∈oddFour29179MediumCofactors at check
  rw [formula] at check
  exact check res small

theorem five_odd_four_29179_medium_cofactors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P)
    (qp : q.Prime) (qmin : 997≤q) (shift : r+1=q*k) (res : k%6=2) (small : k<30986) :
    k∈oddFour29179MediumCofactors := by
  apply medium_cofactor_of_prime_divisors res small
  intro d hd
  rcases five_odd_four_29179_cofactor_prime_divisors prime balance no2mod3 no313
    required mem qp qmin shift res small d hd with h|h|⟨h,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem supplier_cases_from_medium_cofactors {a e r q threshold : ℕ}
    {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P)
    (qp : q.Prime) (qmin : 997≤q) (qres : q%6=1) (divides : q∣r+1) (cut : threshold≤30986)
    (table : ∀ k∈oddFour29179MediumCofactors, k<threshold → (¬q∣k) →
      k∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives.image (fun k => q*k-1) ∨ q*threshold-1≤r := by
  have lower := Nat.le_of_dvd (show 0<r+1 by omega) divides
  obtain ⟨k,shift⟩ := divides
  have rem := cofactor_mod_six (prime r mem).1 (by omega) (no2mod3 r mem) qres shift
  have formula : q*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  by_cases small : k<threshold
  · have entry := five_odd_four_29179_medium_cofactors prime balance no2mod3 no313 required mem
      qp qmin shift rem (small.trans_le cut)
    have noRepeat : ¬q∣k := by
      intro div
      obtain ⟨_,_,_,_,_,square,_,_⟩ := facts prime (hK5 e) balance
      have q5 : q∉({5}:Finset ℕ) := by simp only [Finset.mem_singleton]; omega
      apply square q qp (by omega) q5 r mem
      rw [shift]
      exact mul_dvd_mul (dvd_refl q) div
    rcases table k entry small noRepeat with hit|⟨d,_,low,high,div⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨k,hit,formula⟩)
    · have impossible := (Nat.dvd_prime (formula ▸ (prime r mem).1)).mp div
      omega
  · exact Or.inr (formula ▸ Nat.sub_le_sub_right (Nat.mul_le_mul_left q (by omega : threshold≤k)) 1)

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_4999_medium_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P) (divides : 4999∣r+1) :
    r=63987199 ∨ r=99680059 ∨ 154899013≤r := by
  have table : ∀ k∈oddFour29179MediumCofactors, k<30986 → (¬4999∣k) →
      k∈({12800,19940}:Finset ℕ) ∨
        ∃ d∈({5,7,11,13,17,19,23,31,41,43,59,73,79,83,107,151,269,347,743,929,1289}:Finset ℕ),
          1<d ∧ d<4999*k-1 ∧ d∣4999*k-1 := by decide +kernel
  simpa [or_assoc] using supplier_cases_from_medium_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 4999) (by decide) (by decide) divides le_rfl table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_4999_needs_supplier_above_63987198 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1) (four : 4∣e)
    (required : oddFour29179RequiredSupport⊆P) : ∃ r∈P, 4999∣r+1 ∧ 63987199≤r := by
  have core : oddFourCore⊆P := fun _ hp =>
    required (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  obtain ⟨r,hr,div,_⟩ := five_odd_four_4999_needs_large_supplier prime balance no2mod3 core four
    (required (by decide +kernel)) (required (by decide +kernel))
  have cases := five_odd_four_29179_4999_medium_supplier_cases prime balance no2mod3 no313 required hr div
  exact ⟨r,hr,div,by omega⟩

theorem five_odd_four_29179_4999_supplier_cases_with_199399 {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (small997 : 199399∈P)
    (mem : r∈P) (divides : 4999∣r+1) : r=63987199 ∨ 154899013≤r := by
  rcases five_odd_four_29179_4999_medium_supplier_cases prime balance no2mod3 no313 required mem divides
    with first|rfl|large
  · exact Or.inl first
  · obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    have equal := unique 997 (by norm_num) (by decide) (by decide) 99680059 mem 199399 small997
      (by decide) (by decide)
    omega
  · exact Or.inr large

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_medium_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P) (divides : 29179∣r+1) :
    r=14939647 ∨ r=148170961 ∨ r=149396479 ∨ r=373491199 ∨ 904140493≤r := by
  have table : ∀ k∈oddFour29179MediumCofactors, k<30986 → (¬29179∣k) →
      k∈({512,5078,5120,12800}:Finset ℕ) ∨
        ∃ d∈({5,7,11,13,17,19,23,31,61,89,137,227,353,461,587,937,5527}:Finset ℕ),
          1<d ∧ d<29179*k-1 ∧ d∣29179*k-1 := by decide +kernel
  simpa [or_assoc] using supplier_cases_from_medium_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 29179) (by decide) (by decide) divides le_rfl table

theorem five_odd_four_29179_79999_medium_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : r∈P) (divides : 79999∣r+1) :
    r=3999949 ∨ 39999499≤r := by
  have table : ∀ k∈oddFour29179MediumCofactors, k<500 → (¬79999∣k) →
      k∈({50}:Finset ℕ) ∨ ∃ d∈({7,11,29,31,37,193,631,919}:Finset ℕ),
        1<d ∧ d<79999*k-1 ∧ d∣79999*k-1 := by decide +kernel
  simpa using supplier_cases_from_medium_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 79999) (by decide) (by decide) divides (by decide) table

end Erdos1052.ForcedCore
