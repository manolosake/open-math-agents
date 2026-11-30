import research.erdos1052.FiveOddFour29179IntermediateSuppliers
import research.erdos1052.FiveOddFour29179Requires524221

/-! The forced 8191 chain must leave a finite list of smaller shifted primes. -/

namespace Erdos1052.ForcedCore

private def startPrime (early : Bool) : ℕ := if early then 163819 else 524221

private def largePrimeBound (early : Bool) : ℕ := startPrime early*511696-1

/-- A prime in the chain, a cofactor cutoff, and proper divisors for composite shifts. -/
private def largeShiftRows (early : Bool) : List (ℕ × ℕ × Finset ℕ) :=
  if early then
    [(163819, 511696, {5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 67, 83, 101, 107, 227, 241,
      283, 331, 439, 557, 787, 4073, 4111, 4229, 9341, 9521, 10501, 20177, 21577, 29803}),
     (524220799, 160, {7, 13, 17, 23, 419, 2683}),
     (819094999, 103, {7, 29, 79, 97}),
     (1638189997, 52, {5, 13, 17, 167, 13477}),
     (6551449447, 13, {5, 7}),
     (13420052479, 7, {19}),
     (16378623619, 6, {11}),
     (16381899979, 6, {7}),
     (20968831999, 4, ∅),
     (26205797791, 4, {83}),
     (26834862751, 4, {7}),
     (41619855139, 3, {19}),
     (41937663997, 2, ∅),
     (51193437499, 2, ∅),
     (65526289447, 2, ∅),
     (66591768223, 2, ∅)]
  else
    [(524221, 511696, {5, 7, 11, 13, 17, 19, 29, 37, 41, 43, 47, 53, 73, 83, 97, 107, 179, 191,
      211, 239, 293, 601, 619, 829, 1447, 1597, 1721, 1801, 4007, 5023, 15299, 16193, 46447, 51217,
      57383, 75353, 102301, 171583, 390989}),
     (419376799, 640, {7, 11, 251, 337, 577, 1051}),
     (13419009157, 20, {5, 593}),
     (26211049999, 11, {7, 17}),
     (33550143919, 8, {11}),
     (43142339857, 7, ∅),
     (53680230271, 5, {1307}),
     (67100287999, 4, {4337}),
     (86284679713, 4, {5}),
     (107360460799, 3, {7}),
     (134174364949, 2, ∅),
     (134190091579, 2, ∅),
     (134200575679, 2, ∅),
     (209687351557, 2, ∅),
     (209688399499, 2, ∅)]

private def chainPrimes (early : Bool) : Finset ℕ := ((largeShiftRows early).map Prod.fst).toFinset

private theorem start_in_chain (early : Bool) : startPrime early∈chainPrimes early := by
  cases early <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem large_shift_rows_checked (early : Bool) :
    ∀ row∈largeShiftRows early,
      997≤row.1 ∧ row.1%6=1 ∧ row.2.1≤511696 ∧ largePrimeBound early≤row.1*row.2.1-1 ∧
        ∀ k∈oddFour29179CofactorsWithShort8191 early, k<row.2.1 → ¬row.1∣k →
          row.1*k-1∈chainPrimes early ∨
          ∃ d∈row.2.2, 1<d ∧ d<row.1*k-1 ∧ d∣row.1*k-1 := by
  cases early <;> decide +kernel

private def cubicObstructions : Finset ℕ :=
  {16378623619, 16381899979, 41619855139, 51193437499, 134190091579, 209688399499}

private def twoEvenPowerObstructions : Finset ℕ := {43142339857, 86284679713}

set_option maxRecDepth 16000 in
private theorem chain_prime_cases (early : Bool) :
    ∀ q∈chainPrimes early,
      q=startPrime early ∨ (q%8=5 ∨ q%8=7) ∨ q∈cubicObstructions ∨ q∈twoEvenPowerObstructions := by
  cases early <;> decide +kernel

private theorem fifth_seed_blocked_of_mod_eight {e q : ℕ} (qp : q.Prime) (q2 : q≠2) (four : 4∣e)
    (residue : q%8≠1) : ¬q∣1+5^e := by
  intro d
  have needed := five_power_order_divisor (b:=5) (v:=2) qp q2
    (by simpa only [Nat.add_comm 1 (5^e)] using d) four
  exact residue (by have := qp.pos; omega)

private theorem cubic_seed_blocked {a q : ℕ} (a3 : ¬3∣a) (mem : q∈cubicObstructions) : ¬q∣2^a+1 := by
  apply no_seed_of_three_in_order (b:=2) (m:=(q-1)/3) a3
  all_goals
    simp only [cubicObstructions, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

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

private theorem even_power_seeds_blocked {a e q : ℕ} (odd : Odd a) (four : e%8=4)
    (mem : q∈twoEvenPowerObstructions) : ¬q∣2^a+1 ∧ ¬q∣1+5^e := by
  simp only [twoEvenPowerObstructions, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=3595194988)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=5392792482) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=21571169928)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=10785584964) four (by reduce_mod_char) (by decide) (by decide)⟩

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
    rcases chain_prime_cases early q onChain with rfl | regular | cubic | high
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
    · obtain ⟨nb, nf⟩ := even_power_seeds_blocked odd four high
      exact five_simple_supplier_from_seed_exclusion prime balance hq nb nf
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
  have cases := five_odd_four_29179_supplier_cases_with_short_8191
    (alternatives:=chainPrimes early) prime balance no2mod3 no313 classified short hr
    (prime q hq).1 minimum residue divides cap (by simpa only [has] using table)
  rcases cases with inside | outside
  · have inW : r∈W := Finset.mem_inter.mpr ⟨hr, inside⟩
    exact (not_le_of_gt higher (Finset.le_max' W r inW)).elim
  · exact ⟨r, hr, threshold.trans outside⟩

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
  have classified := five_odd_four_29179_support_up_to_255847_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have earlyBound : largePrimeBound true=83825527023 := by decide +kernel
  have lateBound : largePrimeBound false=268241788815 := by decide +kernel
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

end Erdos1052.ForcedCore
