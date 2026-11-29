import research.erdos1052.FiveSupplierTwentyNine

/-!
# The terminal-13 branch with small supplier 59

The first arithmetically possible supplier of 59 consumes the unique copy
of 19. All later suppliers are at least 8731.
-/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 8192 in
theorem five_terminal_supplier59_gap {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_a : Even a) (terminal : e%4=2) (mem : 59 ∈ P)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=59) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=59*k ∧ k%6=4 ∧
      ((p=4483 ∧ 19 ∈ P ∧ 37 ∉ P) ∨ 8731≤p) := by
  have even_e : Even e := Nat.even_iff.mpr (by omega)
  obtain ⟨p,hp,k,hk,cl,lo⟩ :=
    five_small_supplier_edge prime balance even_a even_e mem (by decide) (by decide) only
  have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  obtain ⟨close,_,unique,_,_,sq,fromFive,noShift⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime hK balance
  have d13 : 13 ∣ 1+5^e :=
    (show 13 ∣ 1+5^2 by decide).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (e0:=2) terminal)
  have h13 := fromFive 13 (by decide) (by decide) (by decide) d13
  have lift (r : ℕ) (dvd : r ∣ k) : r ∣ p+1 := hk ▸ dvd_mul_of_dvd_right dvd 59
  have ex7 : ¬7 ∣ k := by
    intro h
    have := unique 7 (by decide) (by decide) (by decide) p hp 13 h13 (lift 7 h) (by decide)
    omega
  have ex13 : ¬13 ∣ k := fun h =>
    noShift 13 (by decide) (by decide) (by decide) d13 p hp (lift 13 h)
  have ex59 : ¬59 ∣ k := by
    intro h
    apply sq 59 (by decide) (by decide) (by decide) p hp
    rw [hk]
    exact Nat.mul_dvd_mul_left 59 h
  have other (r : ℕ) (pr : r.Prime) (r2 : r ≠ 2) (r5 : r ∉ ({5} : Finset ℕ))
      (r59 : r ≠ 59) (three : 3 ∣ r+1) : ¬r ∣ k := fun h =>
    r59 (only r (close r pr r2 r5 p hp (lift r h)) three)
  have pp := (prime p hp).1
  refine ⟨p,hp,k,hk,cl,?_⟩
  by_cases small : k<148
  · have check_k : ∀ i : Fin 148, i.val%6=4 → ¬7 ∣ i.val → ¬11 ∣ i.val → ¬13 ∣ i.val →
        ¬23 ∣ i.val → ¬59 ∣ i.val → ¬71 ∣ i.val → (59*i.val-1).Prime → i.val=76 := by decide +kernel
    have repr : 59*k-1=p := by omega
    have k76 := check_k ⟨k,small⟩ cl ex7 (other 11 (by decide) (by decide) (by decide)
      (by decide) (by decide)) ex13 (other 23 (by decide) (by decide) (by decide) (by decide)
      (by decide)) ex59 (other 71 (by decide) (by decide) (by decide) (by decide) (by decide))
      (repr.symm ▸ pp)
    change k=76 at k76
    have eq : p=4483 := by omega
    have div19 : 19 ∣ p+1 := by rw [eq]; decide
    have h19 := close 19 (by decide) (by decide) (by decide) p hp div19
    refine Or.inl ⟨eq,h19,?_⟩
    intro h37
    have bad := unique 19 (by decide) (by decide) (by decide) p hp 37 h37 div19 (by decide)
    omega
  · exact Or.inr (by omega)

end Erdos1052.ForcedCore
