import research.erdos1052.FiveOddFour997Consequences

/-! Cofactor restrictions and the first possible large supplier of 997. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour997BadCofactors : Finset ℕ :=
  ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,
    113,131,137,149,167,173,179,191,197}:Finset ℕ) ∪ {97,151,163,193,241}

set_option maxRecDepth 16000 in
theorem five_odd_four_997_cofactor_exclusions {a e r k q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (large : 313<r) (shift : r+1=q*k) :
    ∀ d∈oddFour997BadCofactors, ¬d∣k := by
  have base := five_odd_shift_exclusions prime balance no2mod3 core hr large shift
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have no97 : 97∉P := by
    intro mem
    have same := unique 7 (by decide) (by decide) (by decide) 97 mem 13
      (core (by decide)) (by decide) (by decide)
    omega
  have no151 : 151∉P := by
    intro mem
    have same := unique 19 (by decide) (by decide) (by decide) 151 mem 37
      (core (by decide)) (by decide) (by decide)
    omega
  have no163 : 163∉P := fun mem =>
    no2mod3 41 (close 41 (by decide) (by decide) (by decide) 163 mem (by decide)) (by decide)
  have no193 : 193∉P := fun mem =>
    no97 (close 97 (by decide) (by decide) (by decide) 193 mem (by decide))
  have no241 : 241∉P := fun mem =>
    no2mod3 11 (close 11 (by decide) (by decide) (by decide) 241 mem (by decide)) (by decide)
  have extra : ∀ d∈({97,151,163,193,241}:Finset ℕ), d.Prime ∧ d≠2 ∧ d∉({5}:Finset ℕ) := by decide
  intro d hd div
  change d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,
    113,131,137,149,167,173,179,191,197}:Finset ℕ) ∪ {97,151,163,193,241} at hd
  rcases Finset.mem_union.mp hd with baseMem|extraMem
  · have membership :
        d∈({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,
          113,131,137,149,167,173,179,191,197}:Finset ℕ) := baseMem
    exact base d membership div
  · obtain ⟨dp,d2,d5⟩ := extra d extraMem
    have mem : d∈P := close d dp d2 d5 r hr (shift.symm ▸ div.mul_left q)
    simp only [Finset.mem_insert,Finset.mem_singleton] at extraMem
    rcases extraMem with rfl|rfl|rfl|rfl|rfl
    · exact no97 mem
    · exact no151 mem
    · exact no163 mem
    · exact no193 mem
    · exact no241 mem

set_option maxRecDepth 16000 in
theorem five_odd_four_997_supplier_cases {a e r k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (floor : 133597≤r) (shift : r+1=997*k) (rem : k%6=2) :
    r=199399 ∨ 510463≤r := by
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr (by omega) shift
  have table : ∀ i : Fin 63, let j := 134+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣j) → j=200 ∨
        ∃ d∈({5,7,11,13,17,43,73}:Finset ℕ), d<997*j-1 ∧ d∣997*j-1 := by decide +kernel
  by_cases small : k<512
  · have klo : 134≤k := by omega
    let i : Fin 63 := ⟨(k-134)/6,by omega⟩
    have eq : 134+6*i.val=k := by dsimp [i]; omega
    have opts := table i
    simp only [eq] at opts
    rcases opts blocked with k200|⟨d,hd,less,div⟩
    · exact Or.inl (by omega)
    · have mem : ∀ p∈({5,7,11,13,17,43,73}:Finset ℕ), 1<p := by decide
      have eqr : 997*k-1=r := by omega
      rw [eqr] at less div
      rcases (Nat.dvd_prime (prime r hr).1).mp div with one|same
      · have := mem d hd
        omega
      · omega
  · exact Or.inr (by omega)

end Erdos1052.ForcedCore
