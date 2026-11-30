import research.erdos1052.FiveOddFour29179SmallCofactors
import research.erdos1052.FiveDenseNamedSuppliers

/-! Cofactor cases up to 30986 from the occupied shifts in the 29179 branch. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_no_seed_period dense_square_append_digit)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour29179MediumCofactors : Finset ℕ :=
  {2,8,20,32,50,80,128,200,320,500,512,800,1250,1280,1994,2000,2048,3200,5000,5078,5114,
   5120,7976,8000,8192,9998,10238,12500,12800,16382,19940,20000,20312,20456,20480,25406,25598}

theorem cofactor_ordCompl_mem {k minimum : ℕ} {free : Finset ℕ}
    (kpos : 0 < k) (small : k < minimum^2) (freeFloor : ∀ p∈free, minimum ≤ p)
    (allowed : ∀ d∈k.primeFactors, d=2 ∨ d=5 ∨ d∈free) :
    ordCompl[5] (ordCompl[2] k) ∈ insert 1 free := by
  let evenFree := ordCompl[2] k
  let rest := ordCompl[5] evenFree
  have evenFreePos : 0<evenFree := Nat.ordCompl_pos 2 kpos.ne'
  have restPos : 0<rest := Nat.ordCompl_pos 5 evenFreePos.ne'
  have restDiv : rest∣evenFree := Nat.ordCompl_dvd evenFree 5
  have evenFreeDiv : evenFree∣k := Nat.ordCompl_dvd k 2
  have restSmall : rest < minimum^2 := (Nat.le_of_dvd kpos (restDiv.trans evenFreeDiv)).trans_lt small
  have noTwo : ¬2∣rest := fun hd => Nat.not_dvd_ordCompl Nat.prime_two kpos.ne' (hd.trans restDiv)
  have noFive : ¬5∣rest := fun hd => Nat.not_dvd_ordCompl Nat.prime_five evenFreePos.ne' hd
  by_cases one : rest=1
  · exact one ▸ Finset.mem_insert_self _ _
  have dp := Nat.minFac_prime one
  have div := Nat.minFac_dvd rest
  have divK := div.trans (restDiv.trans evenFreeDiv)
  have eligible : rest.minFac∈free := by
    rcases allowed _ (Nat.mem_primeFactors.mpr ⟨dp,divK,kpos.ne'⟩) with h|h|h
    · exact (noTwo (h ▸ div)).elim
    · exact (noFive (h ▸ div)).elim
    · exact h
  have large := freeFloor _ eligible
  have rp : rest.Prime := by
    by_contra composite
    have sq := Nat.minFac_sq_le_self restPos composite
    exact (not_le_of_gt restSmall) ((Nat.pow_le_pow_left large 2).trans sq)
  have equal := (Nat.prime_dvd_prime_iff_eq dp rp).mp div
  have member : rest∈free := equal ▸ eligible
  exact Finset.mem_insert_of_mem member

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem medium_cofactor_of_prime_divisors {k : ℕ} (res : k%6=2) (small : k<30986)
    (allowed : ∀ d∈k.primeFactors, d=2 ∨ d=5 ∨ d∈oddFour29179UnoccupiedCofactorPrimes) :
    k∈oddFour29179MediumCofactors := by
  have kpos : 0<k := by omega
  let evenFree := ordCompl[2] k
  let rest := ordCompl[5] evenFree
  have residual : rest∈insert 1 oddFour29179UnoccupiedCofactorPrimes :=
    cofactor_ordCompl_mem kpos (small.trans_le (by decide : 30986≤997^2))
      (by decide +kernel) allowed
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

private theorem supplier_from_excluded_seeds {a e q first cutoff : ℕ} {P witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport⊆P) (mem : q∈P)
    (qmin : 997≤q) (res : q%6=1) (cut : cutoff≤30986)
    (nb : ¬q∣2^a+1) (nf : ¬q∣1+5^e)
    (table : ∀ k∈oddFour29179MediumCofactors, k<cutoff → (¬q∣k) →
      k=first ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    ∃ r∈P, q∣r+1 ∧ (r=q*first-1 ∨ q*cutoff-1≤r) := by
  obtain ⟨r,hr,_,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  have entry : ∀ k∈oddFour29179MediumCofactors, k<cutoff → (¬q∣k) →
      k∈({first}:Finset ℕ) ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1 := by
    simpa only [Finset.mem_singleton] using table
  simpa using supplier_cases_from_medium_cofactors prime balance no2mod3 no313 required hr
    (prime q mem).1 qmin res div cut entry

private theorem binary_power_126949 (pp : Nat.Prime 126949) : (2:ZMod 126949)^63474 = -1 := by
  let pf : Fact (Nat.Prime 126949) := ⟨pp⟩
  calc
    _ = ((@legendreSym 126949 pf 2 : ℤ) : ZMod 126949) :=
      (@legendreSym.eq_pow 126949 pf (2:ℤ)).symm
    _ = -1 := by
      rw [@legendreSym.at_two 126949 pf (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      change ((-1:ℤ) : ZMod 126949) = -1
      norm_num

private theorem binary_power_127849 : (2:ZMod 127849)^31962=-1 := by
  have step1 : (2:ZMod 127849)^1=2 := by decide +kernel
  have step3 : (2:ZMod 127849)^3=8 :=
    dense_square_append_digit (b:=2) (n:=1) (bit:=1) step1 (by decide +kernel)
  have step7 : (2:ZMod 127849)^7=128 :=
    dense_square_append_digit (b:=2) (n:=3) (bit:=1) step3 (by decide +kernel)
  have step15 : (2:ZMod 127849)^15=32768 :=
    dense_square_append_digit (b:=2) (n:=7) (bit:=1) step7 (by decide +kernel)
  have step31 : (2:ZMod 127849)^31=3995 :=
    dense_square_append_digit (b:=2) (n:=15) (bit:=1) step15 (by decide +kernel)
  have step62 : (2:ZMod 127849)^62=106749 :=
    dense_square_append_digit (b:=2) (n:=31) (bit:=0) step31 (by decide +kernel)
  have step124 : (2:ZMod 127849)^124=39782 :=
    dense_square_append_digit (b:=2) (n:=62) (bit:=0) step62 (by decide +kernel)
  have step249 : (2:ZMod 127849)^249=57355 :=
    dense_square_append_digit (b:=2) (n:=124) (bit:=1) step124 (by decide +kernel)
  have step499 : (2:ZMod 127849)^499=82510 :=
    dense_square_append_digit (b:=2) (n:=249) (bit:=1) step249 (by decide +kernel)
  have step998 : (2:ZMod 127849)^998=68699 :=
    dense_square_append_digit (b:=2) (n:=499) (bit:=0) step499 (by decide +kernel)
  have step1997 : (2:ZMod 127849)^1997=13532 :=
    dense_square_append_digit (b:=2) (n:=998) (bit:=1) step998 (by decide +kernel)
  have step3995 : (2:ZMod 127849)^3995=70512 :=
    dense_square_append_digit (b:=2) (n:=1997) (bit:=1) step1997 (by decide +kernel)
  have step7990 : (2:ZMod 127849)^7990=22383 :=
    dense_square_append_digit (b:=2) (n:=3995) (bit:=0) step3995 (by decide +kernel)
  have step15981 : (2:ZMod 127849)^15981=44765 :=
    dense_square_append_digit (b:=2) (n:=7990) (bit:=1) step7990 (by decide +kernel)
  have step31962 : (2:ZMod 127849)^31962=127848 :=
    dense_square_append_digit (b:=2) (n:=15981) (bit:=0) step15981 (by decide +kernel)
  exact step31962.trans (by decide +kernel)

private theorem fifth_period_127849 : (5:ZMod 127849)^5327=1 := by
  have step1 : (5:ZMod 127849)^1=5 := by decide +kernel
  have step2 : (5:ZMod 127849)^2=25 :=
    dense_square_append_digit (b:=5) (n:=1) (bit:=0) step1 (by decide +kernel)
  have step5 : (5:ZMod 127849)^5=3125 :=
    dense_square_append_digit (b:=5) (n:=2) (bit:=1) step2 (by decide +kernel)
  have step10 : (5:ZMod 127849)^10=49101 :=
    dense_square_append_digit (b:=5) (n:=5) (bit:=0) step5 (by decide +kernel)
  have step20 : (5:ZMod 127849)^20=59608 :=
    dense_square_append_digit (b:=5) (n:=10) (bit:=0) step10 (by decide +kernel)
  have step41 : (5:ZMod 127849)^41=54827 :=
    dense_square_append_digit (b:=5) (n:=20) (bit:=1) step20 (by decide +kernel)
  have step83 : (5:ZMod 127849)^83=71205 :=
    dense_square_append_digit (b:=5) (n:=41) (bit:=1) step41 (by decide +kernel)
  have step166 : (5:ZMod 127849)^166=44232 :=
    dense_square_append_digit (b:=5) (n:=83) (bit:=0) step83 (by decide +kernel)
  have step332 : (5:ZMod 127849)^332=124426 :=
    dense_square_append_digit (b:=5) (n:=166) (bit:=0) step166 (by decide +kernel)
  have step665 : (5:ZMod 127849)^665=29803 :=
    dense_square_append_digit (b:=5) (n:=332) (bit:=1) step332 (by decide +kernel)
  have step1331 : (5:ZMod 127849)^1331=3332 :=
    dense_square_append_digit (b:=5) (n:=665) (bit:=1) step665 (by decide +kernel)
  have step2663 : (5:ZMod 127849)^2663=24654 :=
    dense_square_append_digit (b:=5) (n:=1331) (bit:=1) step1331 (by decide +kernel)
  have step5327 : (5:ZMod 127849)^5327=1 :=
    dense_square_append_digit (b:=5) (n:=2663) (bit:=1) step2663 (by decide +kernel)
  exact step5327.trans (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_126949_needs_medium_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1) (odd : Odd a) (four : 4∣e)
    (required : oddFour29179RequiredSupport⊆P) (mem : 126949∈P) :
    ∃ r∈P, 126949∣r+1 ∧ (r=40623679 ∨ 64997887≤r) := by
  have nb := odd_binary_blocked_by_negative_even_power (binary_power_126949 (prime _ mem).1)
    (by decide) odd (by decide)
  have nf : ¬126949∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣126949-1) (five_power_order_divisor (b:=5) (v:=2)
      (prime _ mem).1 (by decide) (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  have table : ∀ k∈oddFour29179MediumCofactors, k<512 → (¬126949∣k) →
      k=320 ∨ ∃ d∈({7,11,17,29,31,137,743,967}:Finset ℕ), 1<d ∧ d<126949*k-1 ∧ d∣126949*k-1 := by decide +kernel
  exact supplier_from_excluded_seeds prime balance no2mod3 no313 required mem
    (by decide) (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_127849_needs_medium_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1) (odd : Odd a)
    (required : oddFour29179RequiredSupport⊆P) (mem : 127849∈P) :
    ∃ r∈P, 127849∣r+1 ∧ (r=40911679 ∨ 255697999≤r) := by
  have nb := odd_binary_blocked_by_negative_even_power binary_power_127849 (by decide) odd (by decide)
  have period : (5:ZMod 127849)^(1*5327)=1 := by simpa only [one_mul] using fifth_period_127849
  have nf : ¬127849∣1+5^e := dense_no_seed_period (by decide) period (one_dvd e) (by decide)
  have table : ∀ k∈oddFour29179MediumCofactors, k<2000 → (¬127849∣k) →
      k=320 ∨ ∃ d∈({5,7,11,13,23,29,67,127,673,8761}:Finset ℕ), 1<d ∧ d<127849*k-1 ∧ d∣127849*k-1 := by decide +kernel
  exact supplier_from_excluded_seeds prime balance no2mod3 no313 required mem
    (by decide) (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_131071_needs_medium_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1) (four : 4∣e)
    (required : oddFour29179RequiredSupport⊆P) (mem : 131071∈P) :
    ∃ r∈P, 131071∣r+1 ∧ (r=4194271 ∨ 67108351≤r) := by
  have period : (2:ZMod 131071)^17=1 := by decide +kernel
  have nb := odd_binary_blocked_by_period (a:=a) period (by decide) (by decide)
  have nf : ¬131071∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣131071-1) (five_power_order_divisor (b:=5) (v:=2)
      (prime _ mem).1 (by decide) (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  have table : ∀ k∈oddFour29179MediumCofactors, k<512 → (¬131071∣k) →
      k=32 ∨ ∃ d∈({7,11,13,43,71,311,823,2039}:Finset ℕ), 1<d ∧ d<131071*k-1 ∧ d∣131071*k-1 := by decide +kernel
  exact supplier_from_excluded_seeds prime balance no2mod3 no313 required mem
    (by decide) (by decide) (by decide) nb nf table

private theorem binary_period_199999 (pp : Nat.Prime 199999) : (2:ZMod 199999)^99999=1 := by
  let pf : Fact (Nat.Prime 199999) := ⟨pp⟩
  calc
    _ = ((@legendreSym 199999 pf 2 : ℤ) : ZMod 199999) :=
      (@legendreSym.eq_pow 199999 pf (2:ℤ)).symm
    _ = 1 := by
      rw [@legendreSym.at_two 199999 pf (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      change ((1:ℤ) : ZMod 199999) = 1
      norm_num

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_199999_needs_medium_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1) (four : 4∣e)
    (required : oddFour29179RequiredSupport⊆P) (mem : 199999∈P) :
    ∃ r∈P, 199999∣r+1 ∧ (r=102399487 ∨ 5119574401≤r) := by
  have nb := odd_binary_blocked_by_period (a:=a)
    (binary_period_199999 (prime _ mem).1) (by decide) (by decide)
  have nf : ¬199999∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣199999-1) (five_power_order_divisor (b:=5) (v:=2)
      (prime _ mem).1 (by decide) (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  have table : ∀ k∈oddFour29179MediumCofactors, k<25598 → (¬199999∣k) →
      k=512 ∨ ∃ d∈({5,7,11,13,17,19,31,37,53,83,97,197,349,383,463,1361,1471,5009}:Finset ℕ),
        1<d ∧ d<199999*k-1 ∧ d∣199999*k-1 := by decide +kernel
  exact supplier_from_excluded_seeds prime balance no2mod3 no313 required mem
    (by decide) (by decide) (by decide) nb nf table

private theorem binary_period_799999 (pp : Nat.Prime 799999) : (2:ZMod 799999)^399999=1 := by
  let pf : Fact (Nat.Prime 799999) := ⟨pp⟩
  calc
    _ = ((@legendreSym 799999 pf 2 : ℤ) : ZMod 799999) :=
      (@legendreSym.eq_pow 799999 pf (2:ℤ)).symm
    _ = 1 := by
      rw [@legendreSym.at_two 799999 pf (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      change ((1:ℤ) : ZMod 799999) = 1
      norm_num

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_524287_needs_medium_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1) (four : 4∣e)
    (required : oddFour29179RequiredSupport⊆P) (mem : 524287∈P) :
    ∃ r∈P, 524287∣r+1 ∧ (r=1048573 ∨ 16777183≤r) := by
  have period : (2:ZMod 524287)^19=1 := by decide +kernel
  have nb := odd_binary_blocked_by_period (a:=a) period (by decide) (by decide)
  have nf : ¬524287∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣524287-1) (five_power_order_divisor (b:=5) (v:=2)
      (prime _ mem).1 (by decide) (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  have table : ∀ k∈oddFour29179MediumCofactors, k<32 → (¬524287∣k) →
      k=2 ∨ ∃ d∈({5,11}:Finset ℕ),
        1<d ∧ d<524287*k-1 ∧ d∣524287*k-1 := by decide +kernel
  exact supplier_from_excluded_seeds prime balance no2mod3 no313 required mem
    (by decide) (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_799999_needs_medium_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1) (four : 4∣e)
    (required : oddFour29179RequiredSupport⊆P) (mem : 799999∈P) :
    ∃ r∈P, 799999∣r+1 ∧ (r=399999499 ∨ 4095994879≤r) := by
  have period := binary_period_799999 (prime _ mem).1
  have nb := odd_binary_blocked_by_period (a:=a) period (by decide) (by decide)
  have nf : ¬799999∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣799999-1) (five_power_order_divisor (b:=5) (v:=2)
      (prime _ mem).1 (by decide) (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  have table : ∀ k∈oddFour29179MediumCofactors, k<5120 → (¬799999∣k) →
      k=500 ∨ ∃ d∈({5,7,11,13,17,19,23,37,61,73,643,1511,4523}:Finset ℕ),
        1<d ∧ d<799999*k-1 ∧ d∣799999*k-1 := by decide +kernel
  exact supplier_from_excluded_seeds prime balance no2mod3 no313 required mem
    (by decide) (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_997_medium_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport ⊆ P) (mem : r∈P) (divides : 997∣r+1) :
    r=1993 ∨ r=199399 ∨ r=510463 ∨ 1246249≤r := by
  have table : ∀ k∈oddFour29179MediumCofactors, k<1250 → (¬997∣k) →
      k∈({2,200,512}:Finset ℕ) ∨ ∃ d∈({5,7,11,43,47,61,79,127}:Finset ℕ),
        1<d ∧ d<997*k-1 ∧ d∣997*k-1 := by decide +kernel
  simpa [or_assoc] using supplier_cases_from_medium_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 997) (by decide) (by decide) divides (by decide) table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_510463_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport ⊆ P) (mem : r∈P) (divides : 510463∣r+1) :
    25523149≤r := by
  have table : ∀ k∈oddFour29179MediumCofactors, k<50 → (¬510463∣k) →
      k∈(∅ : Finset ℕ) ∨ ∃ d∈({5,13,67}:Finset ℕ),
        1<d ∧ d<510463*k-1 ∧ d∣510463*k-1 := by decide +kernel
  simpa using supplier_cases_from_medium_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 510463) (by decide) (by decide) divides (by decide) table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_2539_medium_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport ⊆ P) (mem : r∈P) (divides : 2539∣r+1) :
    r=5077 ∨ r=126949 ∨ r=324991 ∨ 3249919≤r := by
  have table : ∀ k∈oddFour29179MediumCofactors, k<1280 → (¬2539∣k) →
      k∈({2,50,128}:Finset ℕ) ∨ ∃ d∈({7,17,19,23,31,113,227,563}:Finset ℕ),
        1<d ∧ d<2539*k-1 ∧ d∣2539*k-1 := by decide +kernel
  simpa [or_assoc] using supplier_cases_from_medium_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 2539) (by decide) (by decide) divides (by decide) table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_324991_medium_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport ⊆ P) (mem : r∈P) (divides : 324991∣r+1) :
    r=649981 ∨ 25999279≤r := by
  have table : ∀ k∈oddFour29179MediumCofactors, k<80 → (¬324991∣k) →
      k∈({2}:Finset ℕ) ∨ ∃ d∈({7,11,31,421}:Finset ℕ),
        1<d ∧ d<324991*k-1 ∧ d∣324991*k-1 := by decide +kernel
  simpa using supplier_cases_from_medium_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 324991) (by decide) (by decide) divides (by decide) table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_649981_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (required : oddFour29179RequiredSupport ⊆ P) (mem : r∈P) (divides : 649981∣r+1) :
    20799391≤r := by
  have table : ∀ k∈oddFour29179MediumCofactors, k<32 → (¬649981∣k) →
      k∈(∅ : Finset ℕ) ∨ ∃ d∈({13,31,619}:Finset ℕ),
        1<d ∧ d<649981*k-1 ∧ d∣649981*k-1 := by decide +kernel
  simpa using supplier_cases_from_medium_cofactors prime balance no2mod3 no313 required mem
    (by norm_num : Nat.Prime 649981) (by decide) (by decide) divides (by decide) table

end Erdos1052.ForcedCore
