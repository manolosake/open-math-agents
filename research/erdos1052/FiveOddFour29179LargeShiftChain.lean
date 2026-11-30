import research.erdos1052.FiveOddBinaryDivisorSieve
import research.erdos1052.FiveOddFour29179ExpandedCofactors
import research.erdos1052.FiveOddFour29179IntermediateSuppliers
import research.erdos1052.FiveOddFour29179Requires524221

/-! The forced 8191 chain must leave a finite list of smaller shifted primes. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_no_seed_period)

private def startPrime (early : Bool) : ℕ := if early then 163819 else 524221

private def largePrimeBound (early : Bool) : ℕ := startPrime early*(4999^2)-1

/-- A prime in the chain, a cofactor cutoff, and proper divisors for composite shifts. -/
private def largeShiftRows (early : Bool) : List (ℕ × ℕ × Finset ℕ) :=
  if early then
    [(163819, 24990001, {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 79, 83, 89, 97, 101,
      107, 109, 113, 127, 131, 139, 149, 167, 173, 193, 227, 239, 241, 251, 257, 263, 277,
      281, 283, 307, 331, 353, 409, 439, 499, 557, 577, 619, 751, 787, 911, 947, 1009, 1109,
      1117, 1423, 1481, 1483, 1667, 2153, 2267, 2399, 2549, 2731, 2957, 4073, 4111, 4139,
      4229, 4931, 5569, 5827, 5843, 7307, 9341, 9521, 10501, 20177, 21577, 28289, 29803,
      32647, 32999, 33409, 40699, 44189, 44741, 52627, 68207, 73693, 156671, 281419, 358441,
      377831, 566431, 631259, 1289333}),
     (524220799, 7810, {7, 11, 13, 17, 23, 71, 109, 113, 179, 419, 617, 2683, 72931, 241973}),
     (819094999, 4999, {7, 11, 13, 17, 29, 79, 89, 97, 127, 397, 184879}),
     (1638189997, 2500, {5, 7, 11, 13, 17, 53, 167, 647, 1213, 13477, 141319}),
     (6551449447, 625, {5, 7, 11, 17, 29, 59, 587, 967, 60443}),
     (13420052479, 306, {7, 13, 19, 23, 79, 3019, 14243}),
     (16378623619, 250, {7, 11, 13, 19, 137, 257}),
     (16381899979, 250, {7, 11, 17, 107, 1201, 71437, 81937}),
     (20968831999, 196, {11, 13, 19, 29}),
     (26205797791, 157, {7, 11, 23, 41, 83, 1069}),
     (26834862751, 153, {7, 11, 19, 431}),
     (41619855139, 99, {7, 11, 13, 19, 1301}),
     (41937663997, 98, {5, 7, 19, 47, 191}),
     (51193437499, 80, {7, 11, 255733}),
     (65526289447, 63, {5, 17, 19}),
     (66591768223, 62, {5, 7, 985433}),
     (104823191167, 40, {5, 7, 31, 3659}),
     (107359109287, 39, {5, 19, 563, 383627}),
     (214678902007, 20, {5, 40883}),
     (262057977919, 16, {19, 43}),
     (262105157791, 16, {7, 2339}),
     (262110072361, 16, {7}),
     (327572472349, 13, {13, 337}),
     (382405968079, 11, {13, 17}),
     (409547499499, 10, {11, 109321}),
     (419343876199, 10, {11, 527057}),
     (419371397791, 10, {71, 211}),
     (511934374999, 8, {619}),
     (536697255019, 8, ∅),
     (611849548927, 7, ∅),
     (654712462639, 7, {7}),
     (670950201919, 7, {7}),
     (670979689339, 7, {17}),
     (819094998499, 5, {809}),
     (819094999999, 5, {97}),
     (838585529311, 5, {139}),
     (1047204766549, 4, {7}),
     (1048236826249, 4, {7}),
     (1048436357791, 4, {7}),
     (1048441599949, 4, {43}),
     (1073394510037, 4, {113}),
     (1073394510079, 4, {47}),
     (1073591092879, 4, {7}),
     (1073603870761, 4, {23}),
     (1078554808579, 4, {11}),
     (1223699097853, 4, {5}),
     (1310524478407, 4, {7}),
     (1310525788939, 4, {17}),
     (1310535290461, 4, {13}),
     (1342005247903, 4, {5}),
     (1637862361999, 3, {11}),
     (1638110056327, 3, {31}),
     (1638188689447, 3, {839}),
     (1638189999967, 3, {37}),
     (1677375504799, 3, {13}),
     (1677449223349, 3, {7}),
     (1677485591167, 3, {953}),
     (1677506559919, 3, ∅),
     (2047639208599, 2, ∅),
     (2096880578887, 2, ∅),
     (2552562130399, 2, ∅),
     (2620579779199, 2, ∅),
     (2680844202367, 2, ∅),
     (2683800807679, 2, ∅),
     (2683869611659, 2, ∅),
     (2683977732199, 2, ∅),
     (2684010490879, 2, ∅),
     (3276311196019, 2, ∅),
     (3276314472349, 2, ∅),
     (3329588411119, 2, ∅),
     (3355013119837, 2, ∅),
     (3988378328749, 2, ∅)]
  else
    [(524221, 24990001, {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
      97, 101, 103, 107, 109, 127, 131, 137, 157, 163, 173, 179, 191, 193, 197, 211, 229,
      239, 251, 257, 263, 271, 277, 293, 347, 359, 421, 457, 487, 509, 547, 593, 601, 617,
      619, 659, 673, 691, 761, 829, 971, 997, 1049, 1193, 1217, 1423, 1447, 1451, 1597, 1721,
      1741, 1759, 1777, 1801, 1997, 2557, 3037, 3061, 3449, 3457, 3547, 3877, 4007, 4423,
      4663, 4783, 5023, 5297, 5479, 9923, 10141, 11699, 13913, 15299, 15473, 16193, 34589,
      46447, 48889, 51217, 56503, 57383, 64997, 75353, 78017, 99721, 101833, 102301, 112261,
      168433, 171583, 219721, 379499, 390989, 395429, 402343, 472921, 770669, 1086641}),
     (419376799, 31238, {7, 11, 13, 17, 23, 61, 97, 181, 191, 239, 251, 283, 337, 577, 1051, 1451, 9907}),
     (13419009157, 977, {5, 7, 11, 13, 19, 151, 593, 250037}),
     (26211049999, 500, {7, 17, 19, 3271, 6043, 17569, 56999}),
     (33550143919, 391, {7, 11, 13, 37, 53, 107, 16361}),
     (43142339857, 304, {5, 7, 17, 2237, 1139911}),
     (53680230271, 245, {11, 13, 19, 29, 37, 53, 71, 1307}),
     (67100287999, 196, {11, 41, 283, 359, 449, 4337}),
     (86284679713, 152, {5, 7, 19, 53, 457711}),
     (107360460799, 123, {7, 13, 17, 139, 6277}),
     (134174364949, 98, {7, 17, 19, 23, 17981, 1486649}),
     (134190091579, 98, {7, 11, 13, 31, 307}),
     (134200575679, 98, {7, 11, 17, 19, 197, 593}),
     (209687351557, 63, {5, 11, 29, 61, 397}),
     (209688399499, 63, {11, 13, 179, 241}),
     (268380183139, 49, {47, 173, 1117}),
     (274842779647, 48, {5, 7, 13, 71}),
     (343536699487, 39, {5, 7, 13, 329201}),
     (523770169939, 26, {11, 31, 79}),
     (536802303991, 25, {13, 29, 461}),
     (687106949119, 20, {17, 601}),
     (1048391674783, 13, {5, 643}),
     (1073520732631, 13, {7, 347539}),
     (1223699564719, 11, {73, 149}),
     (1717679303671, 8, {277}),
     (2096842062319, 7, {7}),
     (2147135825059, 7, {137}),
     (2147209210879, 7, ∅),
     (2147209215979, 7, {443}),
     (2621101854673, 5, {5}),
     (2683797637831, 5, {15173}),
     (2684011519999, 5, {6991}),
     (3267280773439, 5, {7}),
     (3329589681499, 4, {7}),
     (3354359123749, 4, {7}),
     (3355014391999, 4, {7}),
     (3355014399871, 4, {363277}),
     (3434863742719, 4, {71}),
     (3435533697157, 4, {71}),
     (3451386140197, 4, {11}),
     (4193679930871, 4, {7}),
     (4193767989979, 4, {19}),
     (4193767999999, 4, {7}),
     (4294082930239, 4, {7}),
     (4294418421757, 4, {103}),
     (5241957325477, 3, {260387}),
     (5242105155799, 3, {11}),
     (5367603662779, 3, {11}),
     (5367839562649, 3, {7}),
     (5496845108539, 3, {19}),
     (6709494094579, 2, ∅),
     (8380322719039, 2, ∅),
     (8387368249279, 2, ∅),
     (8628467971399, 2, ∅),
     (10483907311861, 2, ∅),
     (10993701749941, 2, ∅),
     (13069101076477, 2, ∅),
     (13094254248499, 2, ∅)]

private def chainPrimes (early : Bool) : Finset ℕ := ((largeShiftRows early).map Prod.fst).toFinset

private theorem start_in_chain (early : Bool) : startPrime early∈chainPrimes early := by
  cases early <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem large_shift_rows_checked (early : Bool) :
    ∀ row∈largeShiftRows early,
      163819≤row.1 ∧ row.1%6=1 ∧ row.2.1≤4999^2 ∧ largePrimeBound early≤row.1*row.2.1-1 ∧
        ∀ k∈oddFour29179LongChainCofactors early, k<row.2.1 → ¬row.1∣k →
          row.1*k-1∈chainPrimes early ∨
          ∃ d∈row.2.2, 1<d ∧ d<row.1*k-1 ∧ d∣row.1*k-1 := by
  cases early <;> decide +kernel

private def cubicObstructions : Finset ℕ :=
  {16378623619, 16381899979, 41619855139, 51193437499, 134190091579, 209688399499,
   409547499499, 523770169939, 670979689339, 819094998499, 1078554808579, 2147135825059,
   2147209215979, 3329589681499, 4193767989979, 5367603662779, 5496845108539, 6709494094579,
   13094254248499}

private def wideResidueObstructions : Finset ℕ :=
  {43142339857, 86284679713, 262110072361, 1048236826249, 1073603870761, 2621101854673, 5367839562649}

set_option maxRecDepth 16000 in
private theorem chain_prime_cases (early : Bool) :
    ∀ q∈chainPrimes early,
      q=startPrime early ∨ (q%8=5 ∨ q%8=7) ∨ q∈cubicObstructions ∨
        q∈wideResidueObstructions ∨ q=268380183139 ∨ q∈oddBinaryDivisorObstructionPrimes := by
  cases early <;> decide +kernel

private theorem fifth_seed_blocked_of_mod_eight {e q : ℕ} (qp : q.Prime) (q2 : q≠2) (four : 4∣e)
    (residue : q%8≠1) : ¬q∣1+5^e := by
  intro d
  have needed := five_power_order_divisor (b:=5) (v:=2) qp q2
    (by simpa only [Nat.add_comm 1 (5^e)] using d) four
  exact residue (by have := qp.pos; omega)

private def cubicExponent (q : ℕ) : ℕ :=
  if q=13094254248499 then 1454917138722 else (q-1)/3

set_option maxRecDepth 16000 in
private theorem cubic_seed_blocked {a q : ℕ} (a3 : ¬3∣a) (mem : q∈cubicObstructions) : ¬q∣2^a+1 := by
  apply no_seed_of_three_in_order (b:=2) (m:=cubicExponent q) a3
  all_goals
    simp only [cubicObstructions, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [cubicExponent, if_pos, if_neg] <;> reduce_mod_char <;> decide

private theorem fifth_seed_blocked_by_even_power {p e m : ℕ} (four : e%8=4)
    (negative : ((5:ZMod p)^4)^m= -1) (even : Even m) (different : (1:ZMod p)≠ -1) :
    ¬p∣1+5^e := by
  intro div
  have zero := (ZMod.natCast_eq_zero_iff (1+5^e) p).mpr div
  push_cast at zero
  have flip : (5:ZMod p)^e= -1 := by linear_combination zero
  have odd : Odd (e/4) := Nat.odd_iff.mpr (by omega)
  have flip' : ((5:ZMod p)^4)^(e/4)= -1 := by
    rw [←pow_mul, show 4*(e/4)=e by omega]
    exact flip
  have eq : (((5:ZMod p)^4)^(e/4))^m = (((5:ZMod p)^4)^m)^(e/4) := by
    rw [←pow_mul ((5:ZMod p)^4) (e/4) m, ←pow_mul ((5:ZMod p)^4) m (e/4), Nat.mul_comm (e/4) m]
  rw [flip', even.neg_one_pow, negative, odd.neg_one_pow] at eq
  exact different eq

private theorem wide_residue_seeds_blocked {a e q : ℕ} (odd : Odd a) (a3 : ¬3∣a) (four : e%8=4)
    (mem : q∈wideResidueObstructions) : ¬q∣2^a+1 ∧ ¬q∣1+5^e := by
  have even : 2∣e := ⟨e/2, by omega⟩
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  simp only [wideResidueObstructions, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=3595194988)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=5392792482) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=21571169928)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=10785584964) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=65527518090)
      (by reduce_mod_char) (by decide) odd (by decide),
      dense_no_seed_period (b:=5) (k:=2) (u:=6552751809)
        (by decide) (by reduce_mod_char) even (by decide)⟩
  · exact ⟨odd_binary_blocked_by_period (m:=43676534427)
      (by reduce_mod_char) (by decide) (by decide),
      dense_no_seed_period (b:=5) (k:=4) (u:=43676534427)
        (by decide) (by reduce_mod_char) fourDvd (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=268400967690)
      (by reduce_mod_char) (by decide) odd (by decide),
      dense_no_seed_period (b:=5) (k:=2) (u:=134200483845)
        (by decide) (by reduce_mod_char) even (by decide)⟩
  · exact ⟨no_seed_of_three_in_order (b:=2) (m:=36404192426) a3
      (by reduce_mod_char) (by reduce_mod_char; decide),
      fifth_seed_blocked_by_even_power (m:=327637731834) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=1341959890662)
      (by reduce_mod_char) (by decide) odd (by decide),
      dense_no_seed_period (b:=5) (k:=2) (u:=74553327259)
        (by decide) (by reduce_mod_char) even (by decide)⟩

private theorem next_after_524221 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1))=2^(a+1)*5^e*(∏ q∈P,q))
    (odd : Odd a) (a3 : ¬3∣a) (four : 4∣e) (present : 524221∈P) :
    ∃ r∈P, 524221<r ∧ 524221∣r+1 := by
  obtain ⟨nb, nf⟩ := five_odd_four_29179_intermediate_unseeded (has:=false)
    (prime 524221 present).1 odd a3 four (by decide +kernel)
  exact five_simple_supplier_from_seed_exclusion prime balance present nb nf

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_524221_next_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1))=2^(a+1)*5^e*(∏ q∈P,q))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (four : 4∣e)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (present : 524221∈P) :
    ∃ r∈P, 524221∣r+1 ∧ (r=419376799 ∨ r=13419009157 ∨ r=26211049999 ∨ 43142339857≤r) := by
  obtain ⟨r, hr, _, divides⟩ := next_after_524221 prime balance odd a3 four present
  let alternatives : Finset ℕ := {419376799, 13419009157, 26211049999}
  let witnesses : Finset ℕ := {5, 7, 11, 17, 19, 29, 37, 41, 43, 73, 83, 97, 107, 239, 601, 619,
    829, 1447, 1597, 1801, 5023, 15299, 51217, 75353, 102301}
  have table (early : Bool) : ∀ k∈oddFour29179CofactorsWithShort8191 early, k<82298 → ¬524221∣k →
      524221*k-1∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<524221*k-1 ∧ d∣524221*k-1 := by
    cases early <;> decide +kernel
  have cases := five_odd_four_29179_supplier_cases_with_short_8191
    prime balance no2mod3 no313 classified short hr (prime 524221 present).1
    (by decide) (by decide) divides (by decide) (table (decide (163819∈P)))
  exact ⟨r, hr, divides, by simpa [alternatives, or_assoc] using cases⟩

set_option maxRecDepth 16000 in
private theorem chain_forces_large_prime {a e : ℕ} {P : Finset ℕ} {early : Bool}
    (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1))=2^(a+1)*5^e*(∏ q∈P,q))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (four : e%8=4)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (has : decide (163819∈P)=early) (short : 163819∈P ∨ 262111∈P)
    (startMem : startPrime early∈P) : ∃ r∈P, largePrimeBound early≤r := by
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  have next (q : ℕ) (hq : q∈P) (onChain : q∈chainPrimes early) : ∃ r∈P, q<r ∧ q∣r+1 := by
    rcases chain_prime_cases early q onChain with rfl | regular | cubic | high | rfl | special
    · cases early
      · exact next_after_524221 prime balance odd a3 fourDvd hq
      · obtain ⟨r, hr, dr, cases⟩ := five_odd_four_29179_163819_large_supplier_cases
          prime balance a3 no2mod3 no313 fourDvd classified hq
        have higher : 163819 < r := by omega
        exact ⟨r, hr, higher, dr⟩
    · have aboveTwo : 2<q := by rcases regular with h | h <;> omega
      have notOne : q%8≠1 := by rcases regular with h | h <;> omega
      exact five_simple_supplier_from_seed_exclusion prime balance hq
        (odd_binary_blocked_by_mod_eight (prime q hq).1 aboveTwo odd regular)
        (fifth_seed_blocked_of_mod_eight (prime q hq).1 (prime q hq).2 fourDvd notOne)
    · have notOne : q%8≠1 :=
        (by decide +kernel : ∀ q∈cubicObstructions, q%8≠1) q cubic
      exact five_simple_supplier_from_seed_exclusion prime balance hq (cubic_seed_blocked a3 cubic)
        (fifth_seed_blocked_of_mod_eight (prime q hq).1 (prime q hq).2 fourDvd notOne)
    · obtain ⟨nb, nf⟩ := wide_residue_seeds_blocked odd a3 four high
      exact five_simple_supplier_from_seed_exclusion prime balance hq nb nf
    · have no103 := five_odd_binary_excludes_103 prime balance odd no2mod3
      exact five_simple_supplier_from_seed_exclusion prime balance hq
        (five_odd_binary_seed_excludes_268380183139 no103)
        (fifth_seed_blocked_of_mod_eight (prime _ hq).1 (prime _ hq).2 fourDvd (by decide))
    · have sieve := five_odd_binary_divisor_sieve prime balance odd a3 no2mod3
      have no73 := five_odd_binary_excludes_73 prime balance odd no2mod3
      have notOne : q%8≠1 :=
        (by decide +kernel : ∀ q∈oddBinaryDivisorObstructionPrimes, q%8≠1) q special
      exact five_simple_supplier_from_seed_exclusion prime balance hq
        (five_odd_binary_seed_blocked_by_divisor_sieve sieve no73 special)
        (fifth_seed_blocked_of_mod_eight (prime q hq).1 (prime q hq).2 fourDvd notOne)
  let W := P ∩ chainPrimes early
  have nonempty : W.Nonempty := ⟨startPrime early, Finset.mem_inter.mpr ⟨startMem, start_in_chain early⟩⟩
  let q := W.max' nonempty
  obtain ⟨hq, onChain⟩ := Finset.mem_inter.mp (W.max'_mem nonempty)
  obtain ⟨r, hr, higher, divides⟩ := next q hq onChain
  change q∈((largeShiftRows early).map Prod.fst).toFinset at onChain
  obtain ⟨⟨c, cutoff, witnesses⟩, row, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp onChain)
  dsimp at eq
  subst c
  obtain ⟨minimum, residue, cap, threshold, table⟩ := large_shift_rows_checked early (q, cutoff, witnesses) row
  have cases := five_odd_four_29179_long_chain_supplier_cases
    (alternatives:=chainPrimes early) prime balance no2mod3 no313 classified short hr
    (prime q hq).1 minimum residue divides cap (by simpa only [has] using table)
  rcases cases with inside | outside
  · have inW : r∈W := Finset.mem_inter.mpr ⟨hr, inside⟩
    exact (not_le_of_gt higher (Finset.le_max' W r inW)).elim
  · exact ⟨r, hr, threshold.trans outside⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_long_chain_prime_bound_if_131071_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) : ∃ r∈P, (if 163819∈P then 4093836973818 else 13100283314220)≤r := by
  have classified := five_odd_four_29179_support_up_to_255847_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have earlyBound : largePrimeBound true=4093836973818 := by decide +kernel
  have lateBound : largePrimeBound false=13100283314220 := by decide +kernel
  by_cases has : 163819∈P
  · simpa only [if_pos has, earlyBound] using chain_forces_large_prime (early:=true) prime balance odd a3 no2mod3
      no313 four classified (decide_eq_true has) (Or.inl has) has
  · have startMem := five_odd_four_29179_has_524221_if_131071_163819_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477 absent has
    have short := five_odd_four_29179_8191_uses_one_of_two_short_suppliers
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477 absent
    have p262111 := (short.resolve_left (fun h => has h.1)).1
    simpa only [if_neg has, lateBound] using chain_forces_large_prime (early:=false) prime balance odd a3 no2mod3
      no313 four classified (decide_eq_false has) (Or.inr p262111) startMem

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_expanded_prime_bound_if_131071_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) : ∃ r∈P, (if 163819∈P then 429441679359 else 1374213898239)≤r := by
  obtain ⟨r, hr, bound⟩ := five_odd_four_29179_long_chain_prime_bound_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 absent
  have weaker : (if 163819∈P then 429441679359 else 1374213898239) ≤
      (if 163819∈P then 4093836973818 else 13100283314220) := by
    by_cases h : 163819∈P <;> norm_num [h]
  exact ⟨r, hr, weaker.trans bound⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_large_prime_if_131071_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) : ∃ r∈P, (if 163819∈P then 83825527023 else 268241788815)≤r := by
  obtain ⟨r, hr, bound⟩ := five_odd_four_29179_expanded_prime_bound_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 absent
  have weaker : (if 163819∈P then 83825527023 else 268241788815) ≤
      (if 163819∈P then 429441679359 else 1374213898239) := by
    by_cases h : 163819∈P <;> norm_num [h]
  exact ⟨r, hr, weaker.trans bound⟩

end Erdos1052.ForcedCore
