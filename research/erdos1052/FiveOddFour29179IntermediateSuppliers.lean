import research.erdos1052.FiveOddFour29179IntermediateSupport
import Mathlib.Tactic.ReduceModChar

/-! Exponent obstructions and ordinary suppliers in the intermediate support. -/

namespace Erdos1052.ForcedCore

private def intermediateThreeModEight : Finset ℕ := {389539, 409579, 999979, 1249939}

set_option maxRecDepth 16000 in
private theorem intermediate_candidate_residues (has : Bool) :
    ∀ p∈oddFour29179IntermediateCandidates has, 255848≤p ∧ p%6=1 ∧ p%8≠1 ∧
      (p∈intermediateThreeModEight ∨ p%8=5 ∨ p%8=7) := by
  cases has <;> decide +kernel

private theorem intermediate_cubic_obstruction {p : ℕ} (mem : p∈intermediateThreeModEight) :
    (2 : ZMod p)^((p-1)/3) ≠ 1 := by
  simp only [intermediateThreeModEight, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem odd_binary_blocked_by_mod_eight {a p : ℕ} (prime : p.Prime) (large : 2<p)
    (odd : Odd a) (residue : p%8=5 ∨ p%8=7) : ¬p∣2^a+1 := by
  let primeFact : Fact p.Prime := ⟨prime⟩
  have twoNonzero : (2 : ZMod p)≠0 := by
    intro zero
    have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast zero)
    have lower := Nat.le_of_dvd (by decide : 0<2) div
    omega
  have signs : (1 : ZMod p)≠-1 := by
    intro equal
    exact twoNonzero (by linear_combination equal)
  have halfSymbol := (@legendreSym.eq_pow p primeFact (2:ℤ)).symm
  rw [Int.cast_two, ←show (p-1)/2=p/2 by omega, @legendreSym.at_two p primeFact (by omega),
    ZMod.χ₈_nat_eq_if_mod_eight] at halfSymbol
  rcases residue with res | res
  · have half : (2 : ZMod p)^((p-1)/2)=-1 := by
      simpa [res, show p%2≠0 by omega] using halfSymbol
    exact odd_binary_blocked_by_negative_even_power half ⟨(p-1)/4, by omega⟩ odd signs
  · have half : (2 : ZMod p)^((p-1)/2)=1 := by
      simpa [res, show p%2≠0 by omega] using halfSymbol
    exact odd_binary_blocked_by_period half ⟨(p-1)/4, by omega⟩ (Ne.symm signs)

private theorem intermediate_no_binary_seed {a p : ℕ} (prime : p.Prime) (large : 255848≤p)
    (primeRes : p%6=1) (odd : Odd a) (a3 : ¬3∣a)
    (cases : p∈intermediateThreeModEight ∨ p%8=5 ∨ p%8=7) : ¬p∣2^a+1 := by
  rcases cases with cubic | residue
  · have twoNonzero : (2 : ZMod p)≠0 := by
      intro zero
      have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast zero)
      have lower := Nat.le_of_dvd (by decide : 0<2) div
      omega
    have period : (2 : ZMod p)^(3*((p-1)/3))=1 := by
      rw [show 3*((p-1)/3)=p-1 by omega]
      exact @ZMod.pow_card_sub_one_eq_one p ⟨prime⟩ (2 : ZMod p) twoNonzero
    exact no_seed_of_three_in_order (b:=2) a3 period (intermediate_cubic_obstruction cubic)
  · exact odd_binary_blocked_by_mod_eight prime (by omega) odd residue

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_intermediate_unseeded {a e p : ℕ} {has : Bool}
    (prime : p.Prime) (odd : Odd a) (a3 : ¬3∣a) (four : 4∣e)
    (mem : p∈oddFour29179IntermediateCandidates has) : ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  obtain ⟨large, primeRes, noEightOne, cases⟩ := intermediate_candidate_residues has p mem
  refine ⟨intermediate_no_binary_seed prime large primeRes odd a3 cases, ?_⟩
  intro seed
  have needed : 8∣p-1 := five_power_order_divisor (b:=5) (v:=2) prime (by omega)
    (by simpa only [Nat.add_comm 1 (5^e)] using seed) four
  exact noEightOne (by omega)

def oddFour29179IntermediateSupplierPairs : Finset (ℕ × ℕ) :=
  {(262111,524221), (409579,819157), (524287,1048573)}

set_option maxRecDepth 16000 in
private theorem intermediate_supplier_pairs (has : Bool) :
    ∀ p∈oddFour29179IntermediateCandidates has, 2*p-1∈oddFour29179IntermediateCandidates has →
      (p,2*p-1)∈oddFour29179IntermediateSupplierPairs := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_intermediate_supplier_cases {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (four : 4∣e)
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (mem : p∈P) (large : 255848≤p) (small : p≤1310719) :
    ∃ s∈P, p<s ∧ p∣s+1 ∧ (1310719<s ∨ (p,s)∈oddFour29179IntermediateSupplierPairs) := by
  let has := decide (163819∈P)
  have pKnown := five_odd_four_29179_intermediate_support prime balance no2mod3 no313 classified
    mem large small
  obtain ⟨noBinary, noFive⟩ := five_odd_four_29179_intermediate_unseeded (prime p mem).1 odd a3 four pKnown
  obtain ⟨s, sm, greater, divides⟩ := five_simple_supplier_from_seed_exclusion prime balance mem noBinary noFive
  refine ⟨s, sm, greater, divides, ?_⟩
  by_cases beyond : 1310719<s
  · exact Or.inl beyond
  obtain ⟨k, shift⟩ := divides
  have pRes := (intermediate_candidate_residues has p pKnown).2.1
  have kRes := cofactor_mod_six (prime s sm).1 (by omega) (no2mod3 s sm) pRes shift
  have short : k<8 := by
    by_contra! h
    have lower : 255848*8≤p*k := Nat.mul_le_mul large h
    omega
  have two : k=2 := by omega
  subst k
  have formula : 2*p-1=s := by rw [Nat.mul_comm, ←shift, Nat.add_sub_cancel]
  have sKnown := five_odd_four_29179_intermediate_support prime balance no2mod3 no313
    classified sm (by omega) (by omega)
  exact Or.inr (formula ▸ intermediate_supplier_pairs has p pKnown (formula.symm ▸ sKnown))

end Erdos1052.ForcedCore
