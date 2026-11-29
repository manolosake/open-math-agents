import research.erdos1052.SimpleSupportTransition

/-! The first residual prime consumes distinct odd factors and part of the power of three. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

private theorem prime_support_factorization {S : Finset ℕ} (primes : ∀ r∈S, r.Prime)
    (q : ℕ) : (∏ r∈S,r).factorization q = if q∈S then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
  calc
    _ = ∑ r∈S, if q=r then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [(primes r hr).factorization,Finsupp.single_apply]
      by_cases eq : q=r
      · subst r; simp
      · simp [eq,Ne.symm eq]
    _ = _ := by simp

private theorem factorization_two_three_support {S : Finset ℕ} (primes : ∀ r∈S, r.Prime)
    (a b q : ℕ) : (2^a*3^b*(∏ r∈S,r)).factorization q =
      (if q=2 then a else 0)+(if q=3 then b else 0)+(if q∈S then 1 else 0) := by
  have nz : (∏ r∈S,r) ≠ 0 := (Finset.prod_pos fun r hr => (primes r hr).pos).ne'
  rw [Nat.factorization_mul (by positivity) nz,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    Finsupp.single_apply,Finsupp.single_apply,prime_support_factorization primes]
  simp only [eq_comm]

set_option maxRecDepth 12000 in
theorem least_prime_updates_three_budget {a b p : ℕ} {F R : Finset ℕ}
    (primes : ∀ q∈F∪R,q.Prime ∧ 3<q) (disjoint : Disjoint F R)
    (mem : p∈R) (least : ∀ q∈R,p≤q)
    (ledger : (∏ q∈R,(q+1))∣2^a*3^b*(∏ q∈F,q)*(∏ q∈R,q)) :
    let D := ((p+1).primeFactors.erase 2).erase 3
    let u := (p+1).factorization 2
    let v := (p+1).factorization 3
    let F' := insert p (F\D)
    let R' := R.erase p
    D⊆F ∧ 0<u ∧ v≤b ∧ p+1=2^u*3^v*(∏ q∈D,q) ∧ Disjoint F' R' ∧
      (∏ q∈R',(q+1))∣2^a*3^(b-v)*(∏ q∈F',q)*(∏ q∈R',q) := by
  classical
  let D := ((p+1).primeFactors.erase 2).erase 3
  let u := (p+1).factorization 2
  let v := (p+1).factorization 3
  let F' := insert p (F\D)
  let R' := R.erase p
  change D⊆F ∧ 0<u ∧ v≤b ∧ p+1=2^u*3^v*(∏ q∈D,q) ∧ Disjoint F' R' ∧ _
  let S := F∪R
  have pData := primes p (Finset.mem_union.mpr (Or.inr mem))
  have p2 : p≠2 := by have := pData.2; omega
  have p1nz : p+1≠0 := by omega
  have prodNZ : (∏ q∈S,q)≠0 := (Finset.prod_pos fun q hq => (primes q hq).1.pos).ne'
  have hit : p+1∣2^a*3^b*(∏ q∈S,q) := by
    rw [show S=F∪R from rfl,Finset.prod_union disjoint,←mul_assoc]
    exact (Finset.dvd_prod_of_mem (fun q => q+1) mem).trans ledger
  have fx := (Nat.factorization_le_iff_dvd p1nz (mul_ne_zero (by positivity) prodNZ)).mpr hit
  have value (q : ℕ) : (p+1).factorization q ≤
      (if q=2 then a else 0)+(if q=3 then b else 0)+(if q∈S then 1 else 0) :=
    (fx q).trans_eq (factorization_two_three_support (fun r hr => (primes r hr).1) a b q)
  have not3 : 3∉S := fun h => (lt_irrefl 3) (primes 3 h).2
  have vBound : v≤b := by simpa [v,not3] using value 3
  have oddPrime (q : ℕ) (hq : q∈D) : q.Prime ∧ q≠2 ∧ q≠3 ∧ (p+1).factorization q=1 ∧ q∈F := by
    have q3 := Finset.ne_of_mem_erase hq
    have inTwo := Finset.mem_of_mem_erase hq
    have q2 := Finset.ne_of_mem_erase inTwo
    obtain ⟨qp,dvd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase inTwo)
    have positive := qp.factorization_pos_of_dvd p1nz dvd
    have bound : (p+1).factorization q ≤ (if q∈S then 1 else 0) := by
      simpa [q2,q3] using value q
    have qS : q∈S := by
      by_contra h
      simp [h] at bound
      omega
    have one : (p+1).factorization q=1 := by simp [qS] at bound; omega
    have qF : q∈F := by
      rcases Finset.mem_union.mp qS with h|h
      · exact h
      · have low := least q h
        have twice := two_mul_le qp q2 pData.1 p2 dvd
        have qlo := qp.two_le
        omega
    exact ⟨qp,q2,q3,one,qF⟩
  have sub : D⊆F := fun q hq => (oddPrime q hq).2.2.2.2
  have positiveD : 0 < ∏ q∈D,q := Finset.prod_pos (fun q hq => (oddPrime q hq).1.pos)
  have div2 : 2∣p+1 := by
    have par := Nat.odd_iff.mp (pData.1.odd_of_ne_two p2)
    omega
  have shape : p+1=2^u*3^v*(∏ q∈D,q) := by
    apply Nat.eq_of_factorization_eq p1nz (mul_ne_zero (by positivity) positiveD.ne')
    intro q
    rw [factorization_two_three_support (fun r hr => (oddPrime r hr).1)]
    by_cases q2 : q=2
    · subst q
      have no : 2∉D := fun h => (oddPrime 2 h).2.1 rfl
      simp [no,u]
    by_cases q3 : q=3
    · subst q
      have no : 3∉D := fun h => (oddPrime 3 h).2.2.1 rfl
      simp [no,v]
    by_cases h : q∈D
    · simp [q2,q3,h,(oddPrime q h).2.2.2.1]
    · have absent : q∉(p+1).primeFactors := fun pos =>
        h (Finset.mem_erase.mpr ⟨q3,Finset.mem_erase.mpr ⟨q2,pos⟩⟩)
      have zero : (p+1).factorization q=0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using absent)
      simp [q2,q3,h,zero]
  have notF : p∉F := fun hp => Finset.disjoint_left.mp disjoint hp mem
  have noCollision : Disjoint F' R' := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq hr
    rcases Finset.mem_insert.mp hq with rfl|other
    · exact (Finset.ne_of_mem_erase hr) rfl
    · exact Finset.disjoint_left.mp disjoint (Finset.mem_sdiff.mp other).1 (Finset.mem_of_mem_erase hr)
  have residual : (∏ r∈R',(r+1))∣2^a*3^(b-v)*(∏ r∈F',r)*(∏ r∈R',r) := by
    have consume : (3^v*(∏ r∈D,r))*(∏ r∈R',(r+1))∣∏ r∈R,(r+1) := by
      refine ⟨2^u,?_⟩
      rw [←Finset.mul_prod_erase R (fun r => r+1) mem,shape]
      ring
    have combined := consume.trans ledger
    have eqF := Finset.prod_sdiff (f:=fun r=>r) sub
    have eqR := Finset.mul_prod_erase R (fun r=>r) mem
    have split : (3:ℕ)^b=3^v*3^(b-v) := by rw [←pow_add,show v+(b-v)=b by omega]
    have eq : 2^a*3^b*(∏ r∈F,r)*(∏ r∈R,r) =
        (3^v*(∏ r∈D,r))*(2^a*3^(b-v)*(∏ r∈F',r)*(∏ r∈R',r)) := by
      rw [split,←eqF,←eqR,show F'=insert p (F\D) from rfl,
        Finset.prod_insert (fun h => notF (Finset.mem_sdiff.mp h).1)]
      change _ = (3^v*(∏ r∈D,r))*(2^a*3^(b-v)*(p*(∏ r∈F\D,r))*(∏ r∈R',r))
      ring
    rw [eq] at combined
    exact Nat.dvd_of_mul_dvd_mul_left (mul_pos (by positivity) positiveD) combined
  exact ⟨sub,Nat.prime_two.factorization_pos_of_dvd p1nz div2,vBound,shape,noCollision,residual⟩

end Erdos1052.ForcedCore
