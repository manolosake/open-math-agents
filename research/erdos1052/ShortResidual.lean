import research.erdos1052.ExceptionalResidual

/-! Exact residual tests for small exponents, including saturation of the available power of two. -/

namespace Erdos1052.ForcedCore

def shortLeft (a c : ℕ) (D : Finset ℕ) := (2^a+1)*sigma c*shifts D

def shortRight (a c : ℕ) (D : Finset ℕ) := 2^(a+1)*(c*supportProd D)

private theorem short_residual {a c : ℕ} {D S : Finset ℕ} (H : Completion a c S) (hd : D ⊆ S) :
    shortLeft a c D*shifts (S\D) = shortRight a c D*supportProd (S\D) := by
  have h := strip_forced_balance (n := sigma c*shifts D) (d := 2*c*supportProd D) H hd
    (by ring)
  unfold shortLeft shortRight
  rw [pow_succ]
  linear_combination h

private theorem support_odd {S : Finset ℕ} (hs : ∀ q ∈ S, Odd q) : Odd (supportProd S) := by
  unfold supportProd
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (hs q (Finset.mem_insert_self ..)).mul (ih (fun p h => hs p (Finset.mem_insert_of_mem h)))

theorem short_excess {a c : ℕ} {D S : Finset ℕ} (H : Completion a c S) (hd : D ⊆ S)
    (hgt : shortRight a c D < shortLeft a c D) : False := by
  let T := S\D
  have hs : supportProd T ≤ shifts T := Finset.prod_le_prod' fun q _ => by omega
  have hp : 0 < supportProd T := Finset.prod_pos fun q h => (H.primes q (Finset.sdiff_subset h)).1.pos
  have hl : shortRight a c D*supportProd T < shortLeft a c D*shifts T :=
    (Nat.mul_lt_mul_of_pos_right hgt hp).trans_le (Nat.mul_le_mul_left _ hs)
  exact (Nat.ne_of_lt hl) (short_residual H hd).symm

theorem short_exact {a c : ℕ} {D S : Finset ℕ} (H : Completion a c S) (hd : D ⊆ S)
    (he : shortLeft a c D = shortRight a c D) : S = D := by
  let T := S\D
  have hpos : 0 < shortRight a c D := by
    exact Nat.mul_pos (by positivity) (Nat.mul_pos H.core_pos
      (Finset.prod_pos (fun q h => (H.primes q (hd h)).1.pos)))
  have hx := short_residual H hd
  rw [he] at hx
  have same : shifts T = supportProd T := Nat.eq_of_mul_eq_mul_left hpos hx
  apply Finset.Subset.antisymm _ hd
  intro q hq
  by_contra hD
  have hT : T.Nonempty := ⟨q,Finset.mem_sdiff.mpr ⟨hq,hD⟩⟩
  have lt : supportProd T < shifts T := Finset.prod_lt_prod_of_nonempty
    (fun q h => (H.primes q (Finset.sdiff_subset h)).1.pos) (fun q _ => by omega) hT
  exact (Nat.ne_of_lt lt) same.symm

theorem short_two_saturated {a c : ℕ} {D S : Finset ℕ} (H : Completion a c S)
    (hc : Odd c) (hodd : ∀ q ∈ S, q ≠ 2) (hd : D ⊆ S)
    (hv : 2^(a+1) ∣ shortLeft a c D) : shortLeft a c D = shortRight a c D := by
  let T := S\D
  have od (q : ℕ) (hq : q ∈ S) := (H.primes q hq).1.odd_of_ne_two (hodd q hq)
  obtain ⟨k,hk⟩ := hv
  have hx := short_residual H hd
  rw [hk, shortRight, mul_assoc, mul_assoc] at hx
  have hcan : k*shifts T = c*supportProd D*supportProd T := Nat.eq_of_mul_eq_mul_left (by positivity) hx
  have ho : Odd (k*shifts T) := hcan ▸
    (hc.mul (support_odd fun q h => od q (hd h))).mul (support_odd fun q h => od q (Finset.sdiff_subset h))
  have hsh := (Nat.odd_mul.mp ho).2
  have hT : T = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro q hq
    obtain ⟨u,hu⟩ := od q (Finset.sdiff_subset hq)
    have h2 : 2 ∣ 1+q := ⟨u+1, by omega⟩
    have hdiv : 2 ∣ shifts T := h2.trans (Finset.dvd_prod_of_mem (fun q => 1+q) hq)
    obtain ⟨v,hv⟩ := hsh
    obtain ⟨k,hk⟩ := hdiv
    omega
  have h := short_residual H hd
  change shortLeft a c D*shifts T = shortRight a c D*supportProd T at h
  simpa [hT, shifts, supportProd] using h

end Erdos1052.ForcedCore
