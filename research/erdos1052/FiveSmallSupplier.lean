import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# The predecessor of the unique small supplier of three

With both exceptional exponents even, a supplier congruent to three modulo
four must come from another simple prime. Its cofactor is four modulo six.
-/

namespace Erdos1052.ForcedCore

theorem five_small_supplier_unseeded_edge {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (qP : q ∈ P) (q3 : 3 ∣ q+1) (qlarge : 4<q)
    (two_seed : ¬q ∣ 2^a+1) (five_seed : ¬q ∣ 1+5^e)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=4 ∧ 4*q-1≤p := by
  obtain ⟨qp,q2⟩ := prime q qP
  have rhs : q ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) :=
    (Finset.dvd_prod_of_mem (fun p => p) qP).mul_left _
  rw [←balance] at rhs
  rcases qp.dvd_mul.mp rhs with seed | product
  · rcases qp.dvd_mul.mp seed with d | d
    · exact (two_seed d).elim
    · exact (five_seed d).elim
  obtain ⟨p,hp,div⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp product
  obtain ⟨pp,p2⟩ := prime p hp
  have p3 : p≠3 := by
    intro h
    subst p
    have le := Nat.le_of_dvd (by decide : 0<3+1) div
    omega
  have diff : p≠q := by
    intro h
    subst p
    have d : q ∣ 1 := by simpa using Nat.dvd_sub div (dvd_refl q)
    exact qp.not_dvd_one d
  have nz3 : p%3 ≠ 0 := fun h => p3
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
  have not3 : ¬3 ∣ p+1 := fun d => diff (only p hp d)
  have p6 : p%6=1 := by
    have mod3 : p%3=1 := by omega
    have classify : ∀ z : Fin 6, z.val%2=1 → z.val%3=1 → z.val=1 := by decide
    exact classify ⟨p%6,Nat.mod_lt _ (by decide)⟩
      ((Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)).trans (Nat.odd_iff.mp (pp.odd_of_ne_two p2)))
      ((Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)).trans mod3)
  have q6 : q%6=5 := by have := Nat.odd_iff.mp (qp.odd_of_ne_two q2); omega
  obtain ⟨k,hk⟩ := div
  have mod6 : (p+1)%6=(q%6*(k%6))%6 := by rw [hk,Nat.mul_mod]
  rw [q6] at mod6
  have k6 : k%6=4 := by omega
  have lo := Nat.mul_le_mul_left q (show 4≤k by omega)
  refine ⟨p,hp,k,hk,k6,?_⟩
  rw [Nat.mul_comm q 4,←hk] at lo
  omega


theorem five_small_supplier_edge {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_a : Even a) (even_e : Even e)
    (qP : q ∈ P) (q3 : 3 ∣ q+1) (q4 : q%4=3)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=4 ∧ 4*q-1≤p := by
  obtain ⟨qp,q2⟩ := prime q qP
  have qlarge : 4<q := by have := qp.two_le; omega
  have no_seed (b j : ℕ) (even : Even j) : ¬q ∣ 1+b^j := by
    intro d
    have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
      qp q2 even d
    omega
  have no_two : ¬q ∣ 2^a+1 := by
    simpa only [Nat.add_comm 1 (2^a)] using no_seed 2 a even_a
  exact five_small_supplier_unseeded_edge prime balance qP q3 qlarge no_two (no_seed 5 e even_e) only

end Erdos1052.ForcedCore
