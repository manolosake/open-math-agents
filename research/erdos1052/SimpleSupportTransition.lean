import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! The resource transition for ascending enumeration of a simple prime support. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxRecDepth 12000 in
theorem least_prime_updates_odd_ledger {a p : ℕ} {F R : Finset ℕ}
    (primes : ∀ q∈F∪R, q.Prime ∧ q≠2) (disjoint : Disjoint F R)
    (mem : p∈R) (least : ∀ q∈R, p≤q)
    (ledger : (∏ q∈R, (q+1))∣2^a*(∏ q∈F, q)*(∏ q∈R, q)) :
    let D := (p+1).primeFactors.erase 2
    let F' := insert p (F \ D)
    let R' := R.erase p
    D⊆F ∧ 0<(p+1).factorization 2 ∧ p+1=2^((p+1).factorization 2)*(∏ q∈D, q) ∧ Disjoint F' R' ∧
      (∏ q∈R', (q+1))∣2^a*(∏ q∈F', q)*(∏ q∈R', q) := by
  classical
  let D := (p+1).primeFactors.erase 2
  let F' := insert p (F \ D)
  let R' := R.erase p
  change D⊆F ∧ 0<(p+1).factorization 2 ∧ p+1=2^((p+1).factorization 2)*(∏ q∈D, q) ∧ Disjoint F' R' ∧
    (∏ q∈R', (q+1))∣2^a*(∏ q∈F', q)*(∏ q∈R', q)
  let S := F∪R
  have pPrime := primes p (Finset.mem_union.mpr (Or.inr mem))
  have p1nz : p+1≠0 := by omega
  have prodNZ : (∏ q∈S, q)≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (primes q hq).1.ne_zero)
  have hit : p+1∣2^a*(∏ q∈S, q) := by
    rw [show S=F∪R from rfl,Finset.prod_union disjoint,←mul_assoc]
    exact (Finset.dvd_prod_of_mem (fun q => q+1) mem).trans ledger
  have facLE := (Nat.factorization_le_iff_dvd p1nz (mul_ne_zero (by positivity) prodNZ)).mpr hit
  have oddCap (q : ℕ) (q2 : q≠2) : (p+1).factorization q ≤ (if q∈S then 1 else 0) := by
    have actual := facLE q
    rw [Nat.factorization_mul (by positivity) prodNZ,Finsupp.add_apply,
      Nat.prime_two.factorization_pow,
      Nat.factorization_prod_apply (fun r hr => (primes r hr).1.ne_zero)] at actual
    simp [q2] at actual
    have count : (∑ r∈S, r.factorization q) = if q∈S then 1 else 0 := by
      calc
        _ = ∑ r∈S, if q=r then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [(primes r hr).1.factorization,Finsupp.single_apply]
          by_cases eq : q=r
          · subst r; simp
          · simp [eq,Ne.symm eq]
        _ = _ := by simp
    exact actual.trans_eq count
  have oddPrime (q : ℕ) (hq : q∈D) : q.Prime ∧ q≠2 ∧ q∣p+1 ∧ (p+1).factorization q=1 ∧ q∈F := by
    have q2 := Finset.ne_of_mem_erase hq
    have raw := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)
    obtain ⟨qp,dvd,_⟩ := raw
    have positive := qp.factorization_pos_of_dvd p1nz dvd
    have bound := oddCap q q2
    have qMem : q∈S := by
      by_contra absent
      rw [if_neg absent] at bound
      omega
    have one : (p+1).factorization q=1 := by rw [if_pos qMem] at bound; omega
    have qF : q∈F := by
      rcases Finset.mem_union.mp qMem with left|right
      · exact left
      · have lower := least q right
        have step := two_mul_le qp q2 pPrime.1 pPrime.2 dvd
        have qlo := qp.two_le
        omega
    exact ⟨qp,q2,dvd,one,qF⟩
  have sub : D⊆F := fun q hq => (oddPrime q hq).2.2.2.2
  have div2 : 2∣p+1 := by
    have par := Nat.odd_iff.mp (pPrime.1.odd_of_ne_two pPrime.2)
    omega
  have m2 : 2∈(p+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,div2,p1nz⟩
  have shape : p+1=2^((p+1).factorization 2)*(∏ q∈D,q) := by
    have prod := Nat.prod_primeFactors_pow_factorization p1nz
    calc
      _ = ∏ q∈(p+1).primeFactors, q^((p+1).factorization q) := prod
      _ = 2^((p+1).factorization 2)*(∏ q∈D,q^((p+1).factorization q)) :=
        (Finset.mul_prod_erase _ _ m2).symm
      _ = _ := by
        congr 1
        apply Finset.prod_congr rfl
        intro q hq
        rw [(oddPrime q hq).2.2.2.1,pow_one]
  have notF : p∉F := fun hp => Finset.disjoint_left.mp disjoint hp mem
  have noCollision : Disjoint F' R' := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq hr
    rcases Finset.mem_insert.mp hq with rfl|other
    · exact (Finset.ne_of_mem_erase hr) rfl
    · exact Finset.disjoint_left.mp disjoint (Finset.mem_sdiff.mp other).1 (Finset.mem_of_mem_erase hr)
  have residual : (∏ r∈R', (r+1))∣2^a*(∏ r∈F', r)*(∏ r∈R',r) := by
    have consume : (∏ r∈D,r)*(∏ r∈R',(r+1))∣∏ r∈R,(r+1) := by
      refine ⟨2^((p+1).factorization 2),?_⟩
      calc
        _ = (p+1)*(∏ r∈R',(r+1)) := (Finset.mul_prod_erase R (fun r => r+1) mem).symm
        _ = (2^((p+1).factorization 2)*(∏ r∈D,r))*(∏ r∈R',(r+1)) :=
          congrArg (fun t => t*(∏ r∈R',(r+1))) shape
        _ = _ := by ring
    have combined := consume.trans ledger
    have eqF := Finset.prod_sdiff (f:=fun r=>r) sub
    have eqR := Finset.mul_prod_erase R (fun r=>r) mem
    have eq : 2^a*(∏ r∈F,r)*(∏ r∈R,r) =
        (∏ r∈D,r)*(2^a*(∏ r∈F',r)*(∏ r∈R',r)) := by
      rw [←eqF,←eqR,show F'=insert p (F\D) from rfl,
        Finset.prod_insert (fun h => notF (Finset.mem_sdiff.mp h).1)]
      change _ = (∏ r∈D,r)*(2^a*(p*(∏ r∈F\D,r))*(∏ r∈R',r))
      ring
    rw [eq] at combined
    have pos : 0 < ∏ r∈D,r := Finset.prod_pos (fun r hr => (oddPrime r hr).1.pos)
    exact Nat.dvd_of_mul_dvd_mul_left pos combined
  exact ⟨sub,Nat.prime_two.factorization_pos_of_dvd p1nz div2,shape,noCollision,residual⟩

end Erdos1052.ForcedCore
