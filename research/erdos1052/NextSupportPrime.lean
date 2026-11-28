import research.erdos1052.ResidualSeparation
import research.erdos1052.UniformForestTail

/-!
# An explicit bound for the next simple prime of a unitary perfect balance

After any prescribed subset D of the support has been accounted for, the
least further prime, if there is one, is bounded in terms of c and D alone.
Both the exponent of two and the total number of simple primes are unrestricted.
-/

namespace Erdos1052.ForcedCore

def nextSupportBound (c : ℕ) (D : Finset ℕ) : ℕ :=
  let F := sigma c*shifts D
  let e := (2*c*supportProd D).primeFactorsList.length
  2*((2*e+4)*(F*(F+2)+1))

private theorem separated_from_tail {A L m d : ℚ} (hL : 0 < L) (hm : 0 < m)
    (hs : m*(L+1) < d) (hlo : 1+1/L ≤ A) (hhi : A*(1-m/d) ≤ 1) : False := by
  have hprod : 0 < m*L := mul_pos hm hL
  have hd : 0 < d := by nlinarith
  have ht : 0 ≤ 1-m/d := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hd).mpr
    nlinarith
  have he : ((1+1/L)*(1-m/d))*(L*d) = (L+1)*(d-m) := by field_simp
  have hs' : 1 < (1+1/L)*(1-m/d) := by
    apply (mul_lt_mul_iff_of_pos_right (mul_pos hL hd)).mp
    rw [one_mul, he]
    nlinarith
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hlo ht).trans hhi)) hs'

theorem next_support_prime {a c : ℕ} {D S : Finset ℕ} (H : Completion a c S)
    (hodd : ∀ q ∈ S, q ≠ 2) (hD : D ⊆ S) (hne : (S\D).Nonempty) :
    ∃ q ∈ S\D, q ≤ nextSupportBound c D := by
  classical
  let T := S\D
  let F := sigma c*shifts D
  let P := 2*c*supportProd D
  let e := P.primeFactorsList.length
  let L := F*(F+2)
  let m := 2*e+4
  let n := m*(L+1)
  let K := n.log2+1
  have fs : 0 < sigma c := Finset.prod_pos fun q hq => by omega
  have ds : 0 < shifts D := Finset.prod_pos fun q hq => by omega
  have hF : 0<F := Nat.mul_pos fs ds
  have hP : 0<P := Nat.mul_pos (Nat.mul_pos (by decide) H.core_pos)
    (Finset.prod_pos fun q h => (H.primes q (hD h)).1.pos)
  have hL : 0 < L := Nat.mul_pos hF (by dsimp [F]; omega)
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hn : 4 ≤ n := (show 4 ≤ m from hm).trans (Nat.le_mul_of_pos_right m (by omega))
  have hd : n < 2^K := Nat.lt_log2_self
  have hsize : 2^K ≤ nextSupportBound c D := by
    change 2^(n.log2+1) ≤ 2*n
    rw [pow_succ]
    have hle := Nat.log2_self_le (show n ≠ 0 by omega)
    omega
  have pr (q : ℕ) (h : q ∈ T) := H.primes q (Finset.sdiff_subset h)
  have eqn : (2^a+1)*F*shifts T = 2^a*P*supportProd T :=
    strip_forced_balance H hD (by dsimp [F,P]; ring)
  have lower := residual_separation hF (fun q h => (pr q h).1.pos) hne eqn
  by_contra! h
  have large (q : ℕ) (hq : q ∈ T) : 2^K ≤ 1+q := by have hq' := h q hq; omega
  have hdvd : shifts T ∣ 2^a*P*supportProd T := eqn ▸ dvd_mul_left _ _
  have upper := uniform_forest_tail hP (fun q h => ⟨(pr q h).1,hodd q (Finset.sdiff_subset h)⟩)
    hdvd (by omega : 4 < 2^K) large
  apply separated_from_tail (L := (L:ℚ)) (m := (m:ℚ)) (d := (2:ℚ)^K)
  · exact_mod_cast hL
  · exact_mod_cast (show 0 < m by omega)
  · change m*(L+1) < 2^K at hd
    exact_mod_cast hd
  · simpa only [L, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using lower
  · simpa only [m, e, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using upper

/-- The bound applies to the original unitary divisor equation with no
cardinality restriction on S. -/
theorem next_prime_of_balance {a c : ℕ} {D S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hb : sigma (2^a*c)*shifts S = 2*(2^a*c)*supportProd S)
    (hD : D ⊆ S) (hne : (S\D).Nonempty) : ∃ q ∈ S\D, q ≤ nextSupportBound c D := by
  apply next_support_prime (completion_of_balance ha hc hS hb) _ hD hne
  rintro q hq rfl
  exact (hS 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)

end Erdos1052.ForcedCore
