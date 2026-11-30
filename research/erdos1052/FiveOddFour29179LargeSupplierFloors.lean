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

theorem five_odd_four_29179_large_cofactors_with_short_8191 {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short8191 : 163819∈P ∨ 262111∈P)
    (mem : r∈P) (large : 262111<r) (qp : q.Prime) (qmin : 997≤q)
    (shift : r+1=q*k) (res : k%6=2) (small : k<511696) :
    k∈oddFour29179CofactorsWithShort8191 (decide (163819∈P)) := by
  have original := five_odd_four_29179_large_cofactors prime balance no2mod3 no313 classified
    mem qp qmin shift res small
  refine Finset.mem_filter.mpr ⟨original, ?_⟩
  intro divides
  have rDvd : 8191∣r+1 := by rw [shift]; exact divides.mul_left q
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have p8191 : Nat.Prime 8191 := by norm_num
  rcases short8191 with h | h
  · have equal := unique 8191 p8191 (by decide) (by decide) r mem 163819 h rDvd (by decide)
    omega
  · have equal := unique 8191 p8191 (by decide) (by decide) r mem 262111 h rDvd (by decide)
    omega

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
   (16383439, 20, {11, 3929})]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem short8191_supplier_floor_table (has : Bool) :
    ∀ row∈oddFour29179Short8191SupplierFloors,
      262112<row.1 ∧ row.1%6=1 ∧ row.2.1≤511696 ∧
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
  obtain ⟨qLarge, qRes, cap, table⟩ := short8191_supplier_floor_table has163819 (q,cutoff,witnesses) selected
  have lower := Nat.le_of_dvd (show 0<r+1 by omega) divides
  obtain ⟨k, shift⟩ := divides
  have residue := cofactor_mod_six (prime r mem).1 (by omega) (no2mod3 r mem) qRes shift
  have formula : q*k-1=r := by rw [←shift, Nat.add_sub_cancel]
  by_cases small : k<cutoff
  · have allowed := five_odd_four_29179_large_cofactors_with_short_8191 prime balance no2mod3 no313
      classified short8191 mem (by omega) (prime q qmem).1 (by omega) shift residue (small.trans_le cap)
    obtain ⟨d, _, low, high, factor⟩ := table k allowed small
    rw [formula] at high factor
    have notPrime := (Nat.dvd_prime (prime r mem).1).mp factor
    omega
  · exact formula ▸ Nat.sub_le_sub_right (Nat.mul_le_mul_left q (by omega : cutoff≤k)) 1

end Erdos1052.ForcedCore
