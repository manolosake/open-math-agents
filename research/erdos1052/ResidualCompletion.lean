import research.erdos1052.ForestOddDenominator
import research.erdos1052.ExponentFactorBudget

/-!
# Balanced completions after removing a limiting forest prefix

An exact rational identity for a finite prefix transfers the balance to
its complement. Removing the powers of two gives a new odd balance whose
available factors are the reduced denominator and the frontier primes.
The factored balance is due to @Progren. The reduced denominator and the
forest prefix method use our earlier modules, with the ray capacity
observation also present in @sitrucp's note 245858.
-/

namespace Erdos1052.ForcedCore

theorem residual_completion_balance {a c A W : ℕ} {S E : Finset ℕ}
    (H : Completion a c S) (sub : E ⊆ S)
    (prefixEq : sigma c*shifts E*W = 2*c*supportProd E*A) :
    (2^a+1)*A*shifts (S\E) = 2^a*W*supportProd (S\E) := by
  have ep : 0<supportProd E := Finset.prod_pos fun p hp => (H.primes p (sub hp)).1.pos
  have nonzero : 2*c*supportProd E ≠ 0 := (Nat.mul_pos (Nat.mul_pos (by decide) H.core_pos) ep).ne'
  have splitShift : shifts (S\E)*shifts E = shifts S := Finset.prod_sdiff sub
  have splitProd : supportProd (S\E)*supportProd E = supportProd S := Finset.prod_sdiff sub
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nonzero)
  calc
    (2*c*supportProd E)*((2^a+1)*A*shifts (S\E)) =
        (2^a+1)*(2*c*supportProd E*A)*shifts (S\E) := by ring
    _ = (2^a+1)*(sigma c*shifts E*W)*shifts (S\E) := by rw [prefixEq]
    _ = W*((2^a+1)*sigma c*shifts S) := by rw [← splitShift]; ring
    _ = W*(2*(2^a*c)*supportProd S) := by rw [H.balance]
    _ = (2*c*supportProd E)*(2^a*W*supportProd (S\E)) := by rw [← splitProd]; ring

theorem residual_completion_odd_balance {a b c W : ℕ} {S E : Finset ℕ}
    (H : Completion a c S) (ha : 0<a) (odd : ∀ p ∈ S, p ≠ 2) (sub : E ⊆ S)
    (hW : Odd W) (prefixEq : sigma c*shifts E*W = 2*c*supportProd E*2^b) :
    (2^a+1)*ordCompl[2] (shifts (S\E)) = W*supportProd (S\E) := by
  have balance := residual_completion_balance H sub prefixEq
  have prodOdd : Odd (supportProd (S\E)) := by
    apply Finset.prod_induction (fun p : ℕ => p) Odd (fun _ _ => Odd.mul) odd_one
    intro p hp
    have ps := (Finset.mem_sdiff.mp hp).1
    exact (H.primes p ps).1.odd_of_ne_two (odd p ps)
  have self (n : ℕ) (hn : Odd n) : ordCompl[2] n = n :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr
      (Or.inr (fun h => (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)))
  have reduced := congrArg (fun n : ℕ => ordCompl[2] n) balance
  simpa only [Nat.ordCompl_mul,Nat.ordCompl_self_pow Nat.prime_two,
    self _ (exponent_seed_odd ha),self _ hW,self _ prodOdd,mul_one,one_mul] using reduced

end Erdos1052.ForcedCore
