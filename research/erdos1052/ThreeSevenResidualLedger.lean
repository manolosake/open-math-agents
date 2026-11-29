import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! The initial successor product in the six-factor case containing 17. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators

set_option maxRecDepth 12000 in
theorem three_seven_seventeen_residual_ledger {a : ℕ} {P : Finset ℕ}
    (contains : ({5,7,11,13,17,23,137,547}:Finset ℕ)⊆P)
    (ledger : (∏ p∈P, (p+1))∣2^a*3^6*∏ p∈P.erase 547, p) :
    let R := P \ ({5,7,11,13,17,23,137,547}:Finset ℕ)
    (∏ p∈R, (p+1))∣2^a*(5*11*13*17)*∏ p∈R, p := by
  let B : Finset ℕ := {5,7,11,13,17,23,137,547}
  let R := P \ B
  let consumed : Finset ℕ := {7,23,137}
  let free : Finset ℕ := {5,11,13,17}
  let oddPart : ℕ := 3^6*(7*23*137)
  change (∏ p∈R, (p+1))∣2^a*(5*11*13*17)*∏ p∈R, p
  have used : consumed⊆P.erase 547 := by
    intro p hp
    simp only [consumed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;>
      exact Finset.mem_erase.mpr ⟨by decide,contains (by decide)⟩
  have freeSub : free⊆B := by decide
  have disjoint : Disjoint R free :=
    Finset.disjoint_left.mpr (fun p hp hf => (Finset.mem_sdiff.mp hp).2 (freeSub hf))
  have rest : P.erase 547 \ consumed = R ∪ free := by
    ext p
    by_cases hf : p∈free
    · have mem := contains (freeSub hf)
      simp only [free,Finset.mem_insert,Finset.mem_singleton] at hf
      rcases hf with rfl|rfl|rfl|rfl <;> simp [R,B,consumed,free,mem]
    · simp only [R,B,consumed,free,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union,
        Finset.mem_insert,Finset.mem_singleton] at hf ⊢
      tauto
  have original := Finset.prod_sdiff (f:=fun p => p+1) contains
  change (∏ p∈R, (p+1))*(∏ p∈B, (p+1))=∏ p∈P, (p+1) at original
  have accounted : (∏ p∈B, (p+1))=2^14*oddPart := by decide +kernel
  have consume : oddPart*(∏ p∈R, (p+1))∣∏ p∈P, (p+1) := by
    refine ⟨2^14,?_⟩
    rw [←original,accounted]
    ring
  have denominator := Finset.prod_sdiff (f:=fun p => p) used
  rw [rest,Finset.prod_union disjoint,
    show (∏ p∈free,p)=5*11*13*17 by decide,
    show (∏ p∈consumed,p)=7*23*137 by decide] at denominator
  have div := consume.trans ledger
  have rearrange : 2^a*3^6*(∏ p∈P.erase 547,p)=oddPart*(2^a*(5*11*13*17)*(∏ p∈R,p)) := by
    rw [←denominator]
    dsimp [oddPart]
    ring
  rw [rearrange] at div
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<oddPart) div

set_option maxRecDepth 12000 in
theorem three_seven_seventeen_remaining_mod_three {a : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ 3<p)
    (contains : ({5,7,11,13,17,23,137,547}:Finset ℕ)⊆P)
    (ledger : (∏ p∈P, (p+1))∣2^a*3^6*∏ p∈P.erase 547, p) :
    let R := P \ ({5,7,11,13,17,23,137,547}:Finset ℕ)
    ∀ p∈R, p%3=1 := by
  let R := P \ ({5,7,11,13,17,23,137,547}:Finset ℕ)
  change ∀ p∈R, p%3=1
  intro p hp
  have hpP : p∈P := (Finset.mem_sdiff.mp hp).1
  have p3 : p%3≠0 := by
    intro div
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hpP).1).mp (Nat.dvd_of_mod_eq_zero div)
    have high := (prime p hpP).2
    omega
  have p2 : p%3≠2 := by
    intro mod
    have edge : 3∣p+1 := by omega
    have residual := three_seven_seventeen_residual_ledger contains ledger
    change (∏ r∈R, (r+1))∣2^a*(5*11*13*17)*∏ r∈R,r at residual
    have rhs := (edge.trans (Finset.dvd_prod_of_mem (fun r => r+1) hp)).trans residual
    rcases Nat.prime_three.dvd_mul.mp rhs with fixed | product
    · rcases Nat.prime_three.dvd_mul.mp fixed with dyadic | free
      · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow dyadic)
      · exact (by decide : ¬3∣5*11*13*17) free
    · obtain ⟨r,hr,div⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp product
      have haveR : r∈P := (Finset.mem_sdiff.mp hr).1
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime r haveR).1).mp div
      have high := (prime r haveR).2
      omega
  omega

end Erdos1052.ForcedCore
