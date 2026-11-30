import research.erdos1052.FiveOddFour29179LargeCofactors

/-! Ordinary supplier floors after the slot for 8191 is filled. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour29179CofactorsWithShort8191 (has163819 : Bool) : Finset ℕ :=
  (oddFour29179LargeCofactors has163819).filter (fun k => ¬8191∣k)

set_option maxRecDepth 16000 in
theorem oddFour29179CofactorsWithShort8191_card :
    (oddFour29179CofactorsWithShort8191 false).card = 85 ∧
      (oddFour29179CofactorsWithShort8191 true).card = 86 := by decide +kernel

private theorem large_cofactors_with_short_8191 {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short8191 : 163819∈P ∨ 262111∈P)
    (mem : r∈P) (qp : q.Prime) (qmin : 997≤q)
    (shift : r+1=q*k) (res : k%6=2) (small : k<511696) :
    k∈oddFour29179CofactorsWithShort8191 (decide (163819∈P)) := by
  have original := five_odd_four_29179_large_cofactors prime balance no2mod3 no313 classified
    mem qp qmin shift res small
  refine Finset.mem_filter.mpr ⟨original, ?_⟩
  intro divides
  have rDvd : 8191∣r+1 := by rw [shift]; exact divides.mul_left q
  obtain ⟨_, _, unique, _, _, square, _, _⟩ := facts prime (hK5 e) balance
  have p8191 : Nat.Prime 8191 := by norm_num
  have ordinary : 8191∉({5} : Finset ℕ) := by decide
  have qne : q≠8191 := by
    rintro rfl
    apply square 8191 p8191 (by decide) ordinary r mem
    rw [shift]
    exact Nat.mul_dvd_mul_left 8191 divides
  have impossible {s m : ℕ} (hs : s∈P) (sd : 8191∣s+1) (factor : s+1=8191*m)
      (positive : 0 < m) (small : m<997) : False := by
    have equal := unique 8191 p8191 (by decide) ordinary r mem s hs rDvd sd
    have qDvd : q∣r+1 := ⟨k,shift⟩
    rw [equal, factor] at qDvd
    rcases qp.dvd_mul.mp qDvd with h | h
    · exact qne ((Nat.prime_dvd_prime_iff_eq qp p8191).mp h)
    · exact (Nat.not_le_of_gt small) (qmin.trans (Nat.le_of_dvd positive h))
  rcases short8191 with h | h
  · exact impossible (m:=20) h (by decide) (by decide) (by decide) (by decide)
  · exact impossible (m:=32) h (by decide) (by decide) (by decide) (by decide)

theorem five_odd_four_29179_large_cofactors_with_short_8191 {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short8191 : 163819∈P ∨ 262111∈P)
    (mem : r∈P) (_large : 262111<r) (qp : q.Prime) (qmin : 997≤q)
    (shift : r+1=q*k) (res : k%6=2) (small : k<511696) :
    k∈oddFour29179CofactorsWithShort8191 (decide (163819∈P)) :=
  large_cofactors_with_short_8191 prime balance no2mod3 no313 classified short8191 mem qp qmin shift res small

/-- Below the cofactor cutoff, retain selected shifted numbers and reject the others by divisors. -/
theorem five_odd_four_supplier_cases_from_cofactors {a e r q cutoff : ℕ}
    {P cofactors alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2)
    (mem : r∈P) (qp : q.Prime) (qmin : 997≤q) (qres : q%6=1) (divides : q∣r+1)
    (allowed : ∀ k, r+1=q*k → k%6=2 → k<cutoff → k∈cofactors)
    (table : ∀ k∈cofactors, k<cutoff → ¬q∣k →
      q*k-1∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives ∨ q*cutoff-1≤r := by
  have lower := Nat.le_of_dvd (show 0<r+1 by omega) divides
  obtain ⟨k, shift⟩ := divides
  have residue := cofactor_mod_six (prime r mem).1 (by omega) (no2mod3 r mem) qres shift
  have formula : q*k-1=r := by rw [←shift, Nat.add_sub_cancel]
  by_cases small : k<cutoff
  · have noRepeat : ¬q∣k := by
      intro repeatFactor
      obtain ⟨_, _, _, _, _, square, _, _⟩ := facts prime (hK5 e) balance
      have q5 : q∉({5} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        omega
      apply square q qp (by omega) q5 r mem
      rw [shift]
      exact mul_dvd_mul (dvd_refl q) repeatFactor
    rcases table k (allowed k shift residue small) small noRepeat with hit | ⟨d, _, low, high, factor⟩
    · exact Or.inl (formula ▸ hit)
    · rw [formula] at high factor
      have impossible := (Nat.dvd_prime (prime r mem).1).mp factor
      omega
  · exact Or.inr (formula ▸ Nat.sub_le_sub_right (Nat.mul_le_mul_left q (by omega : cutoff≤k)) 1)

theorem five_odd_four_29179_supplier_cases_with_short_8191 {a e r q cutoff : ℕ}
    {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short8191 : 163819∈P ∨ 262111∈P)
    (mem : r∈P) (qp : q.Prime) (qmin : 997≤q) (qres : q%6=1) (divides : q∣r+1)
    (cut : cutoff≤511696)
    (table : ∀ k∈oddFour29179CofactorsWithShort8191 (decide (163819∈P)), k<cutoff → ¬q∣k →
      q*k-1∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives ∨ q*cutoff-1≤r :=
  five_odd_four_supplier_cases_from_cofactors prime balance no2mod3 mem qp qmin qres divides
    (fun _ shift res small => large_cofactors_with_short_8191 prime balance no2mod3 no313
      classified short8191 mem qp qmin shift res (small.trans_le cut)) table

/-- Each entry gives the divisor being supplied, a cofactor cutoff, and witnesses below it. -/
def oddFour29179Short8191SupplierFloors : List (ℕ × ℕ × Finset ℕ) :=
  [(2620927, 200, {5, 7, 19, 31, 179, 2837}),
   (8190397, 320, {5, 7, 11, 41, 73, 1231}),
   (1999957, 8000, {5, 7, 11, 13, 17, 19, 23, 29, 53, 59, 193, 373, 3061}),
   (3999949, 20480, {7, 11, 13, 19, 23, 31, 53, 79, 83, 101, 113, 239, 281, 439, 743, 1889,
      4019, 4079, 6779}),
   (49860991, 12500, {7, 11, 13, 17, 19, 23, 29, 31, 37, 47, 53, 79, 103, 109, 149, 463,
      3229, 4547, 16363}),
   (2499997, 80, {5, 11, 13, 23, 79}),
   (19999981, 20480, {7, 11, 13, 17, 19, 23, 29, 41, 59, 67, 83, 89, 157, 313, 439, 997,
      1117, 1723, 1811, 15683, 39829}),
   (63987199, 50, {17, 163, 2383, 16001}),
   (10485751, 500, {7, 17, 29, 31, 47, 109, 211, 257, 3079}),
   (14939647, 50, {5, 7, 43, 313}),
   (16383439, 20, {11, 3929}),
   (126949, 320, {7, 17, 29, 31, 137, 743, 967}),
   (127849, 320, {7, 13, 23, 29, 127, 673}),
   (199399, 2000, {7, 11, 13, 17, 31, 43, 47, 103, 199, 2521}),
   (199999, 512, {7, 11, 13, 17, 31, 37, 53, 1361}),
   (255847, 362, {5, 7, 13, 23, 47, 109, 211, 1277}),
   (29179, 512, {7, 11, 13, 23, 31, 61, 353, 461}),
   (799999, 500, {7, 11, 13, 23, 37, 61, 1511}),
   (1048573, 56, {5, 7, 19}),
   (2497849, 122, {7, 11, 23, 61, 229, 971}),
   (3124999, 200, {13, 17, 19, 29, 47, 7649}),
   (3276799, 20, {7, 23}),
   (4999999, 320, {7, 11, 23, 41, 67, 79, 4943}),
   (5081191, 12, {1051, 1657}),
   (7812499, 8192, {7, 11, 13, 17, 23, 29, 67, 173, 191, 439, 991, 5653, 23063}),
   (9999511, 32, {7, 11, 2039}),
   (10485613, 6, {5}),
   (12499999, 1250, {7, 11, 13, 17, 43, 53, 97, 229, 69473}),
   (12798979, 6, {7}),
   (13105549, 80, {7, 11, 13, 499, 787}),
   (16383139, 4, {79}),
   (16459549, 4, {2843}),
   (19999999, 32, {17, 71, 3343}),
   (20479999, 20, {7, 13})]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
private theorem short8191_supplier_floor_table (has : Bool) :
    ∀ row∈oddFour29179Short8191SupplierFloors,
      997≤row.1 ∧ row.1%6=1 ∧ row.2.1≤511696 ∧
        ∀ k∈oddFour29179CofactorsWithShort8191 has, k<row.2.1 →
          ∃ d∈row.2.2, 1<d ∧ d<row.1*k-1 ∧ d∣row.1*k-1 := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_supplier_floor_with_short_8191 {a e r q cutoff : ℕ} {P witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short8191 : 163819∈P ∨ 262111∈P)
    (mem : r∈P) (qmem : q∈P) (divides : q∣r+1)
    (selected : (q,cutoff,witnesses)∈oddFour29179Short8191SupplierFloors) : q*cutoff-1≤r := by
  let has163819 := decide (163819∈P)
  obtain ⟨qMin, qRes, cap, table⟩ := short8191_supplier_floor_table has163819 (q,cutoff,witnesses) selected
  have cases := five_odd_four_29179_supplier_cases_with_short_8191 (alternatives:=(∅ : Finset ℕ))
    prime balance no2mod3 no313 classified short8191 mem (prime q qmem).1 qMin qRes divides cap
    (fun k allowed small _ => Or.inr (table k allowed small))
  exact cases.resolve_left (Finset.notMem_empty r)

end Erdos1052.ForcedCore
