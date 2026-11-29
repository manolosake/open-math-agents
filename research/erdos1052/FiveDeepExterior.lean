import research.erdos1052.FiveLargeMandatory
import research.erdos1052.FiveDeepBinarySupplier

/-!
# The large binary supplier, fifteen compulsory primes, and five exterior shifts

Each of 61, 103, 127, 199 and 499 needs a supplier outside the compulsory
set. Bounds use the occupied shift to 7 and a short primality certificate.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 8192 in
theorem five_deep_binary_mandatory {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (four : 4 ∣ a)
    (sieve : ∀ r : ℕ, 2≤r → r<20 → a % 2^(r+1) ≠ 2^r) :
    ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P ∧
    ∃ q ∈ P, q.Prime ∧ q ∣ 2^a+1 ∧ q%3=2 ∧ 2^21 ∣ q-1 ∧
      104857601≤q ∧ ∀ p ∈ P, 3 ∣ p+1 → p=q := by
  obtain ⟨q,hq,qp,qd,qm,power,large,unique⟩ := five_deep_binary_supplier prime balance (by omega) four sieve
  have h3 := (facts prime (hK5 e) balance).1 3 (by decide) (by decide) (by decide) q hq (by omega)
  have large3 (p : ℕ) (hp : p∈P) (div : 3 ∣ p+1) : 2000001≤p := by
    rw [unique p hp div]
    omega
  exact ⟨five_large_supplier_mandatory_primes prime balance large3 h3 a_min e_min,
    q,hq,qp,qd,qm,power,large,unique⟩

set_option maxRecDepth 8192 in
theorem five_deep_exterior_suppliers {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (dyadic : 2^20 ∣ a) (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (large : 104857601≤q) (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    ∀ c ∈ ({61,103,127,199,499}:Finset ℕ), ∃ p ∈ P,
      p ∉ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ∧
      ∃ k : ℕ, p+1=c*k ∧ (p=q ∨ k%6=2) ∧ (c=61 → 487≤p) ∧ (c=103 → 823≤p) ∧
        (c=127 → 2539≤p) ∧ (c=199 → 397≤p) ∧ (c=499 → p=997 ∨ 12973≤p) := by
  let S : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  let E : Finset ℕ := {61,103,127,199,499}
  have data : ∀ c ∈ E, c∈S ∧ c.Prime ∧ c≠2 ∧ c%24≠1 ∧ c%6=1 ∧ 61≤c ∧ c≤499 := by decide +kernel
  have outside : ∀ p ∈ S, ∀ c ∈ E, ¬c ∣ p+1 := by decide +kernel
  have check : ∀ c ∈ E, ∀ i : Fin 26, i.val%6=2 → ¬7∣i.val → (c*i.val-1).Prime →
      (c=61 → 8≤ i.val) ∧ (c=103 → 8≤ i.val) ∧ (c=127 → 20≤ i.val) ∧
      (c=199 → 2≤ i.val) ∧ (c=499 → i.val=2) := by decide +kernel
  intro c hc
  obtain ⟨hcS,cp,c2,c24,c6,lo,hi⟩ := data c hc
  have cpP := core hcS
  have rhs : c ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) :=
    (Finset.dvd_prod_of_mem (fun p => p) cpP).mul_left _
  rw [←balance] at rhs
  have notTwo : ¬c ∣ 2^a+1 := by
    intro div
    have powDiv : 2097152 ∣ c-1 := five_binary_order_divisor cp c2 div dyadic
    have lower := Nat.le_of_dvd (by omega : 0<c-1) powDiv
    omega
  have notFive : ¬c ∣ 1+5^e := fun dv => c24 (seed5 c cp c2 dv)
  rcases cp.dvd_mul.mp rhs with d | d
  · rcases cp.dvd_mul.mp d with d | d
    · exact (notTwo d).elim
    · exact (notFive d).elim
  obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff cp.prime _).mp d
  have ex : p∉S := fun h => outside p h c hc dv
  obtain ⟨k,eq⟩ := dv
  refine ⟨p,hp,ex,k,eq,?_⟩
  by_cases pq : p=q
  · have far : 104857601≤p := pq ▸ large
    exact ⟨Or.inl pq,by omega,by omega,by omega,by omega,by omega⟩
  have p3 : p≠3 := fun h => ex (h ▸ (show 3∈S by decide))
  have pp := (prime p hp).1
  have pr3 : p%3≠0 := fun z => p3
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)).symm)
  have ind : ¬3 ∣ p+1 := fun dv => pq (unique p hp dv)
  have pm3 : p%3=1 := by omega
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (prime p hp).2)
  have table : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  have pm6 := table ⟨p%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd p (by decide : 2∣6)).trans odd)
    ((Nat.mod_mod_of_dvd p (by decide : 3∣6)).trans pm3)
  change p%6=1 at pm6
  have eq6 : (p+1)%6=(c%6*(k%6))%6 := by rw [eq,Nat.mul_mod]
  rw [c6] at eq6
  have km : k%6=2 := by omega
  refine ⟨Or.inr km,?_⟩
  by_cases big : 26≤k
  · exact ⟨fun h => by subst c; omega, fun h => by subst c; omega,
      fun h => by subst c; omega,fun h => by subst c; omega, fun h => by subst c; omega⟩
  have unused : ¬7∣k := by
    intro d7
    have div7 : 7∣p+1 := eq ▸ dvd_mul_of_dvd_right d7 c
    have h13 := core (show 13∈S by decide)
    have same := (facts prime (hK5 e) balance).2.2.1 7 (by decide) (by decide) (by decide)
      p hp 13 h13 div7 (by decide)
    exact ex (same ▸ (show 13∈S by decide))
  have repr : c*k-1=p := by omega
  obtain ⟨b61,b103,b127,b199,b499⟩ := check c hc ⟨k,by omega⟩ km unused (repr.symm ▸ pp)
  change (c=61 → 8≤k) at b61
  change (c=103 → 8≤k) at b103
  change (c=127 → 20≤k) at b127
  change (c=199 → 2≤k) at b199
  change (c=499 → k=2) at b499
  exact ⟨fun h => by have := b61 h; subst c; omega,fun h => by have := b103 h; subst c; omega,
    fun h => by have := b127 h; subst c; omega,fun h => by have := b199 h; subst c; omega,
    fun h => by have := b499 h; subst c; omega⟩

end Erdos1052.ForcedCore
