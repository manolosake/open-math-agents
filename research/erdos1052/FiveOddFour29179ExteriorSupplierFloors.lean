import research.erdos1052.FiveOddFour29179LargeSupplierFloors

/-! Cofactor certificates for five ordinary suppliers outside the 57.6M profile. -/

namespace Erdos1052.ForcedCore

private def exteriorSupplierFloors : List (ℕ × ℕ × Finset ℕ × Finset ℕ) :=
  [(16382719, 1280, {32765437}, {7, 13, 23, 29, 43, 67, 163, 3229, 12517, 33247}),
   (5081191, 800, {10162381, 40649527}, {7, 11, 13, 17, 19, 71, 241, 797}),
   (10485613, 1250, {20971225}, {5, 7, 11, 31, 89, 101, 109, 163, 281}),
   (16383139, 32, {32766277}, {293, 8539}),
   (16459549, 80, {32919097}, {7, 13, 59})]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem exterior_supplier_floor_table (has : Bool) :
    ∀ row∈exteriorSupplierFloors,
      997≤row.1 ∧ row.1%6=1 ∧ row.2.1≤511696 ∧
        (∀ s∈row.2.2.1, s≤57600000) ∧
        ∀ k∈oddFour29179CofactorsWithShort8191 has, k<row.2.1 →
          row.1*k-1∈row.2.2.1 ∨
            ∃ d∈row.2.2.2, 1<d ∧ d<row.1*k-1 ∧ d∣row.1*k-1 := by
  cases has <;> decide +kernel

private theorem exterior_supplier_floor_of_row {a e r q cutoff : ℕ}
    {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short8191 : 163819∈P ∨ 262111∈P)
    (mem : r∈P) (qmem : q∈P) (divides : q∣r+1) (large : 57600000<r)
    (selected : (q, cutoff, alternatives, witnesses)∈exteriorSupplierFloors) :
    q*cutoff-1≤r := by
  obtain ⟨qMin, qRes, cut, small, table⟩ :=
    exterior_supplier_floor_table (decide (163819∈P)) (q, cutoff, alternatives, witnesses) selected
  have cases := five_odd_four_29179_supplier_cases_with_short_8191 prime balance no2mod3 no313 classified
    short8191 mem (prime q qmem).1 qMin qRes divides cut (fun k allowed below _ => table k allowed below)
  exact cases.resolve_left (fun hr => (Nat.not_le_of_lt large) (small r hr))

def oddFour29179ExteriorSupplierFloor (q : ℕ) : ℕ :=
  match exteriorSupplierFloors.find? (fun row => row.1 == q) with
  | none => 0
  | some row => q*row.2.1-1

theorem five_odd_four_29179_exterior_supplier_floor {a e p q : ℕ} {P : Finset ℕ}
    (prime : ∀ r∈P,r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r∈P,(r+1))=2^(a+1)*5^e*(∏ r∈P,r))
    (no2mod3 : ∀ r∈P,r%3≠2) (no313 : ∀ r∈P,¬313∣r+1)
    (classified : P.filter (fun r => r<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun r => r∈P))
    (short8191 : 163819∈P ∨ 262111∈P)
    (hp : p∈P) (hq : q∈P) (divides : q∣p+1) (large : 57600000<p) :
    oddFour29179ExteriorSupplierFloor q≤p := by
  unfold oddFour29179ExteriorSupplierFloor
  cases found : exteriorSupplierFloors.find? (fun row => row.1 == q) with
  | none => exact Nat.zero_le _
  | some row =>
    have equal : row.1=q := by
      simpa using List.find?_some
        (p := fun row : ℕ × ℕ × Finset ℕ × Finset ℕ => row.1 == q) found
    obtain ⟨r, cutoff, alternatives, witnesses⟩ := row
    dsimp at equal
    subst r
    exact exterior_supplier_floor_of_row prime balance no2mod3 no313 classified short8191
      hp hq divides large (List.mem_of_find?_eq_some found)

end Erdos1052.ForcedCore
