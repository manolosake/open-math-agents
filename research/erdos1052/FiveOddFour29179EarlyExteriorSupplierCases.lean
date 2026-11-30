import research.erdos1052.FiveOddFour29179LargeSupplierFloors

/-! Ordinary supplier cases and their exterior successor floors in the 163819 branch. -/

namespace Erdos1052.ForcedCore

def oddFour29179EarlyExteriorSupplierRows : List (ℕ × ℕ × ℕ × Finset ℕ × Finset ℕ) := [
  (81919, 12500, 167770111, {163837, 655351, 1638379, 2621407, 4095949, 6553519, 10485631, 16383799, 26214079,
    40959499, 41942527, 167770111}, {7, 11, 13, 17, 19, 59, 101, 283, 313, 1303}),
  (126949, 1250, 64997887, {253897, 1015591, 2538979, 4062367, 6347449, 10155919, 16249471, 25389799,
    40623679, 64997887}, {7, 11}),
  (127849, 2048, 255697999, {255697, 1022791, 2556979, 4091167, 6392449, 10227919, 16364671, 25569799,
    40911679, 255697999}, {7, 11, 13, 67, 8761}),
  (199399, 10238, 398797999, {398797, 1595191, 3987979, 6380767, 9969949, 15951919, 25523071, 39879799,
    398797999}, {7, 11, 13, 17, 31, 43, 59, 173, 2521}),
  (255847, 8000, 130993663, {511693, 2046775, 5116939, 8187103, 12792349, 20467759, 32748415, 51169399,
    130993663}, {5, 7, 11, 13, 17, 47, 3659}),
  (389539, 500, 77907799, {779077, 3116311, 7790779, 12465247, 19476949, 31163119, 49860991, 77907799}, {7}),
  (799999, 5120, 399999499, {1599997, 6399991, 15999979, 25599967, 39999949, 399999499}, {7, 11, 13, 17, 19,
    23, 61, 73, 643, 4523}),
  (1048573, 80, 0, {2097145, 8388583, 20971459, 33554335, 52428649}, ∅),
  (2497849, 320, 0, {4995697, 19982791, 49956979}, {7, 11, 61, 199, 229}),
  (2499997, 500, 199999759, {4999993, 19999975, 49999939, 199999759}, {5, 7, 13, 43, 79}),
  (3276799, 32, 65535979, {6553597, 26214391, 65535979}, ∅),
  (12798979, 25406, 639948949, {25597957, 639948949}, {7, 11, 13, 17, 19, 23, 37, 41, 43, 47, 107, 173, 337,
    11887, 15061}),
  (16383439, 512, 327668779, {32766877, 327668779}, {7, 13, 37, 67, 383, 751, 3929}),
  (26213023, 3200, 2097041839, {52426045, 2097041839}, {5, 7, 11, 13, 23, 29, 43, 71, 239, 919, 18413}),
  (26335279, 20, 0, {52670557}, {23}),
  (40623679, 20000, 51998309119, {51998309119}, {7, 11, 13, 23, 29, 37, 47, 61, 73, 149, 173, 223, 383, 503,
    827, 1999, 7583, 14341}),
  (40911679, 320, 1309173727, {1309173727}, {7, 11, 17, 19, 31, 139}),
  (52670557, 512, 16854578239, {16854578239}, {5, 7, 11, 337, 349, 443, 72623}),
  (64997887, 20, 0, ∅, {5, 307}),
  (65535979, 8, 0, ∅, {41}),
  (77907799, 20, 0, ∅, {7, 241}),
  (130993663, 32000, 0, ∅, {5, 7, 11, 13, 17, 19, 23, 59, 61, 79, 89, 131, 157, 167, 349, 383, 853, 1249,
    16063, 31543, 42169, 60493}),
  (167770111, 32, 0, ∅, {13, 67, 4483}),
  (199999759, 1250, 0, ∅, {7, 13, 19, 23, 29, 83, 8803, 17851, 34499}),
  (255697999, 80, 0, ∅, {7, 11, 13, 19, 113}),
  (327668779, 320, 0, ∅, {7, 23, 31, 103, 127, 383, 1979}),
  (398797999, 128, 0, ∅, {7, 11, 13, 31, 193, 5987}),
  (399999499, 8, 0, ∅, {7}),
  (639948949, 128, 0, ∅, {11, 19, 29, 41, 251, 733}),
  (1309173727, 5000, 0, ∅, {5, 7, 11, 17, 23, 41, 149, 163, 389, 479, 1301, 6301, 66047}),
  (2097041839, 32, 0, ∅, {7, 23, 29}),
  (16854578239, 50, 0, ∅, {7, 13, 23, 7283}),
  (51998309119, 128, 0, ∅, {7, 19, 23, 47, 3463})
]

private def extraExteriorSupplierRows : List (ℕ × ℕ × ℕ × Finset ℕ × Finset ℕ) := [
  (163819, 5000, 524220799, {327637, 1310551, 3276379, 5242207, 8190949, 13105519, 20968831, 32763799,
    52422079, 524220799}, {7, 11, 13, 17, 37, 43, 227}),
  (2620927, 5000, 524185399, {5241853, 20967415, 52418539, 524185399}, {5, 7, 11, 19, 31, 37, 137, 2837, 5407,
    233861}),
  (3124999, 512, 624999799, {6249997, 24999991, 624999799}, {7, 11, 13, 17, 29, 47, 7649}),
  (4999999, 20000, 1599999679, {9999997, 39999991, 1599999679}, {7, 11, 19, 23, 29, 31, 41, 43, 67, 167, 311,
    433, 1283, 4943, 121061}),
  (14939647, 80, 746982349, {29879293, 746982349}, {5, 7, 43}),
  (16383139, 1250, 524260447, {32766277, 524260447}, {7, 13, 17, 59, 67, 293, 1087, 12653, 15349}),
  (16777183, 10238, 13421746399, {33554365, 13421746399}, {5, 7, 11, 13, 17, 19, 23, 37, 47, 67, 79, 113,
    1193, 33773, 52571}),
  (19999999, 200, 639999967, {39999997, 639999967}, {7, 11, 13, 71, 3343}),
  (20479999, 32, 409599979, {40959997, 409599979}, {7}),
  (409599979, 50, 0, ∅, {19, 43, 83, 15671}),
  (524185399, 32, 0, ∅, {23, 179, 1237}),
  (524220799, 5120, 0, ∅, {7, 11, 13, 17, 23, 71, 109, 113, 179, 419, 617, 2683, 72931, 241973}),
  (524260447, 20, 0, ∅, {5, 7}),
  (624999799, 8, 0, ∅, {7}),
  (639999967, 3200, 0, ∅, {5, 7, 11, 23, 31, 79, 163, 307, 15199, 17029, 18859, 319387}),
  (746982349, 32, 0, ∅, {7, 5381, 10789}),
  (1599999679, 20, 0, ∅, {13, 311}),
  (13421746399, 9998, 0, ∅, {7, 11, 17, 19, 23, 29, 31, 61, 347, 563, 2237, 7949, 134443, 880603, 2412797})
]

def oddFour29179ExceptionalExteriorSupplierRows : List (ℕ × ℕ × ℕ × Finset ℕ × Finset ℕ) :=
  oddFour29179EarlyExteriorSupplierRows ++ extraExteriorSupplierRows

private def exteriorRowOK (row : ℕ × ℕ × ℕ × Finset ℕ × Finset ℕ) : Prop :=
  997≤row.1 ∧ row.1%6=1 ∧ row.2.1≤511696 ∧
    (∀ p∈row.2.2.2.1, p=row.2.2.1 ∨ p≤57600000) ∧
    ∀ k∈oddFour29179CofactorsWithShort8191 true, k<row.2.1 → ¬row.1∣k →
      row.1*k-1∈row.2.2.2.1 ∨
        ∃ d∈row.2.2.2.2, 1<d ∧ d<row.1*k-1 ∧ d∣row.1*k-1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem early_exterior_rows_checked :
    ∀ row∈oddFour29179EarlyExteriorSupplierRows, exteriorRowOK row := by
  unfold exteriorRowOK
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem extra_exterior_rows_checked :
    ∀ row∈extraExteriorSupplierRows, exteriorRowOK row := by
  unfold exteriorRowOK
  decide +kernel

private theorem exterior_supplier_cases_of_row {a e p q cutoff first : ℕ}
    {P alternatives witnesses : Finset ℕ}
    (prime : ∀ r∈P,r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r∈P,(r+1))=2^(a+1)*5^e*(∏ r∈P,r))
    (no2mod3 : ∀ r∈P,r%3≠2) (no313 : ∀ r∈P,¬313∣r+1)
    (classified : P.filter (fun r => r<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun r => r∈P))
    (p163819 : 163819∈P)
    (hp : p∈P) (hq : q∈P) (divides : q∣p+1) (large : 57600000<p)
    (certified : exteriorRowOK (q,cutoff,first,alternatives,witnesses)) :
    p=first ∨ q*cutoff-1≤p := by
  unfold exteriorRowOK at certified
  obtain ⟨qMin, qRes, cut, small, table⟩ := certified
  have cases := five_odd_four_29179_supplier_cases_with_short_8191 prime balance no2mod3 no313 classified
    (Or.inl p163819) hp (prime q hq).1 qMin qRes divides cut
    (fun k allowed below noRepeat => table k (by simpa only [decide_eq_true p163819] using allowed) below noRepeat)
  rcases cases with known | tail
  · exact Or.inl ((small p known).resolve_right (not_le_of_gt large))
  · exact Or.inr tail

theorem five_odd_four_29179_early_exterior_supplier_cases {a e p q cutoff first : ℕ}
    {P alternatives witnesses : Finset ℕ}
    (prime : ∀ r∈P,r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r∈P,(r+1))=2^(a+1)*5^e*(∏ r∈P,r))
    (no2mod3 : ∀ r∈P,r%3≠2) (no313 : ∀ r∈P,¬313∣r+1)
    (classified : P.filter (fun r => r<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun r => r∈P))
    (p163819 : 163819∈P)
    (hp : p∈P) (hq : q∈P) (divides : q∣p+1) (large : 57600000<p)
    (selected : (q,cutoff,first,alternatives,witnesses)∈oddFour29179EarlyExteriorSupplierRows) :
    p=first ∨ q*cutoff-1≤p :=
  exterior_supplier_cases_of_row prime balance no2mod3 no313 classified p163819 hp hq divides large
    (early_exterior_rows_checked _ selected)

theorem five_odd_four_29179_exceptional_exterior_supplier_cases {a e p q cutoff first : ℕ}
    {P alternatives witnesses : Finset ℕ}
    (prime : ∀ r∈P,r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r∈P,(r+1))=2^(a+1)*5^e*(∏ r∈P,r))
    (no2mod3 : ∀ r∈P,r%3≠2) (no313 : ∀ r∈P,¬313∣r+1)
    (classified : P.filter (fun r => r<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun r => r∈P))
    (p163819 : 163819∈P)
    (hp : p∈P) (hq : q∈P) (divides : q∣p+1) (large : 57600000<p)
    (selected : (q,cutoff,first,alternatives,witnesses)∈oddFour29179ExceptionalExteriorSupplierRows) :
    p=first ∨ q*cutoff-1≤p := by
  have checked : exteriorRowOK (q,cutoff,first,alternatives,witnesses) := by
    rcases List.mem_append.mp selected with old | extra
    · exact early_exterior_rows_checked _ old
    · exact extra_exterior_rows_checked _ extra
  exact exterior_supplier_cases_of_row prime balance no2mod3 no313 classified
    p163819 hp hq divides large checked

end Erdos1052.ForcedCore
