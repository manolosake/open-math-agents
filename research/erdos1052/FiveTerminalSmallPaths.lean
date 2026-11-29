import research.erdos1052.FiveTerminalGrandparents

/-!
# The small pairs force a third supplier and, for the first choice, a fourth

Each finite certificate either gives the smallest remaining cofactor or
exhibits a proper divisor of the proposed prime. The residue restrictions
at both seeds also exclude the first remaining third suppliers.
-/

namespace Erdos1052.ForcedCore

private theorem certified_cofactor {p k cutoff first : ℕ} {D C : Finset ℕ}
    (kp : (p*k-1).Prime) (rem : k%6=2) (excluded : ∀ d∈D, ¬d∣k)
    (certificate : ∀ i : Fin cutoff, i.val%6=2 → (∀ d∈D, ¬d∣i.val) →
      i.val=first ∨ ∃ d∈C, 1<d ∧ d<p*i.val-1 ∧ d∣p*i.val-1) :
    k=first ∨ cutoff≤k := by
  by_cases small : k<cutoff
  · rcases certificate ⟨k,small⟩ rem excluded with hit|⟨d,_,lo,hi,div⟩
    · exact Or.inl hit
    · change d < p*k-1 at hi
      change d ∣ p*k-1 at div
      rcases (Nat.dvd_prime kp).mp div with one | all <;> omega
  · exact Or.inr (by omega)

private theorem excluded_small_cofactors {k : ℕ} (s7 : ¬7∣k) (s13 : ¬13∣k)
    (noOdd : ∀ p : ℕ, p.Prime → p%3=2 → p≠2 → p≠5 → ¬p∣k) :
    ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k := by
  have data : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), d=7 ∨ d=13 ∨
      (d.Prime ∧ d%3=2 ∧ d≠2 ∧ d≠5) := by decide +kernel
  intro d hd
  rcases data d hd with rfl|rfl|⟨pr,c3,c2,c5⟩
  · exact s7
  · exact s13
  · exact noOdd d pr c3 c2 c5

set_option maxRecDepth 12000 in
private theorem check_cofactor_43 {k : ℕ} (kp : (43*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=20 ∨ 74≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={5,7,23}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
private theorem check_cofactor_229 {k : ℕ} (kp : (229*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=2 ∨ 8≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:=∅) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
private theorem check_cofactor_463 {k : ℕ} (kp : (463*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=74 ∨ 80≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={5,7,47,73}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
private theorem check_cofactor_751 {k : ℕ} (kp : (751*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=8 ∨ 38≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={7,19,23}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
private theorem check_cofactor_859 {k : ℕ} (kp : (859*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=0 ∨ 8≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={17}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
private theorem check_cofactor_457 {k : ℕ} (kp : (457*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=0 ∨ 80≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={5,7,11,13,29,73}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
private theorem check_cofactor_34261 {k : ℕ} (kp : (34261*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=0 ∨ 2≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:=∅) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
private theorem check_cofactor_6007 {k : ℕ} (kp : (6007*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,11,17,23,29,41,47,53,59,71}:Finset ℕ), ¬d∣k) : k=0 ∨ 74≤k := by
  apply certified_cofactor (D:={7,13,11,17,23,29,41,47,53,59,71}) (C:={5,7,17,19,41,131}) kp m out
  decide +kernel

theorem five_terminal_named_pair_unseeded {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hp : p∈P)
    (names : p=43 ∨ p=229 ∨ p=463 ∨ p=751) : ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  have evenA := Nat.even_iff.mpr (by omega : a%2=0)
  have evenE := Nat.even_iff.mpr (by omega : e%2=0)
  have pp := prime p hp
  rcases names with rfl|rfl|rfl|rfl
  · exact five_terminal_unseeded_of_mod_four pp.1 pp.2 evenA evenE (by decide)
  · exact five_terminal_229_unseeded prime balance low terminal
  · exact five_terminal_unseeded_of_mod_four pp.1 pp.2 evenA evenE (by decide)
  · exact five_terminal_unseeded_of_mod_four pp.1 pp.2 evenA evenE (by decide)

set_option maxRecDepth 12000 in
theorem five_terminal_small_pair_paths {a e p q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hp : p∈P) (hq : q∈P)
    (qmin : 5<q) (qlt : q<p) (qShift : q∣p+1) (only : ∀ r ∈ P, 3∣r+1 → r=q)
    (names : p=43 ∨ p=229 ∨ p=463 ∨ p=751) :
    ∃ r ∈ P, p<r ∧ ∃ k, r+1=p*k ∧ k%6=2 ∧
      (p=43 → r=859 ∨ 3181 ≤ r) ∧ (p=229 → r=457 ∨ 1831 ≤ r) ∧
      (p=463 → r=34261 ∨ 37039 ≤ r) ∧ (p=751 → r=6007 ∨ 28537 ≤ r) ∧
      (r=859 ∨ r=457 ∨ r=34261 ∨ r=6007 →
        ∃ s ∈ P, r < s ∧ ∃ j, s+1=r*j ∧ j%6=2 ∧
          (r=859 → 6871 ≤ s) ∧ (r=457 → 36559 ≤ s) ∧
          (r=34261 → 68521 ≤ s) ∧ (r=6007 → 444517 ≤ s)) := by
  obtain ⟨bin,five⟩ := five_terminal_named_pair_unseeded prime balance low terminal hp names
  have pmin : 13<p := by rcases names with h|h|h|h <;> omega
  obtain ⟨r,hr,pr,k,eq,m,s7,s13,_,_,res,_⟩ :=
    five_terminal_next_supplier prime balance terminal hq hp pmin qmin
      qlt hp le_rfl qShift only bin five
  have pp : (p*k-1).Prime := (show r=p*k-1 by omega) ▸ (prime r hr).1
  have out := excluded_small_cofactors s7 s13 res
  refine ⟨r,hr,pr,k,eq,m,?_,?_,?_,?_,?_⟩
  · intro h
    subst p
    rcases check_cofactor_43 pp m out with hit|large <;> omega
  · intro h
    subst p
    rcases check_cofactor_229 pp m out with hit|large <;> omega
  · intro h
    subst p
    rcases check_cofactor_463 pp m out with hit|large <;> omega
  · intro h
    subst p
    rcases check_cofactor_751 pp m out with hit|large <;> omega
  · intro first
    obtain ⟨nB,nF⟩ := five_terminal_first_third_unseeded prime balance low terminal first
    obtain ⟨s,hs,rs,j,eqS,mS,t7,t13,_,_,resS,_⟩ :=
      five_terminal_next_supplier prime balance terminal hq hr (by omega) qmin
        (by omega) hp pr.le qShift only nB nF
    have ppS : (r*j-1).Prime := (show s=r*j-1 by omega) ▸ (prime s hs).1
    have outS := excluded_small_cofactors t7 t13 resS
    refine ⟨s,hs,rs,j,eqS,mS,?_,?_,?_,?_⟩
    · intro h
      subst r
      rcases check_cofactor_859 ppS mS outS with hit|large <;> omega
    · intro h
      subst r
      rcases check_cofactor_457 ppS mS outS with hit|large <;> omega
    · intro h
      subst r
      rcases check_cofactor_34261 ppS mS outS with hit|large <;> omega
    · intro h
      subst r
      rcases check_cofactor_6007 ppS mS outS with hit|large <;> omega

end Erdos1052.ForcedCore
