import research.erdos1052.PrimitiveOrderIndices
import research.erdos1052.RadicalExponents

/-!
# A lower bound for the smaller marked prime

Let a=2^s d u, with du odd and every prime of the fixed core dividing d.
For any proper divisor t of u, take the indices i=2^(s+1)dt and 2a.
If i is at least three and differs from six, a genuine registered pair
has both primes strictly larger than i. Thus a pair bound B forces
2^s d t ≤ max(3,⌊(B−1)/2⌋) for every proper t, independently of c.
These implications use the existing Bang theorem by @sebastianbachmaier
and the full marked-pair conversion proved by @DPS0340.
-/

namespace Erdos1052.ForcedCore

theorem cofactor_index_below_smaller_pure_prime {c s d u t : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c (2^s*(d*u)) S) (hc : Odd c) (odd : Odd (d*u))
    (cover : ∀ p ∈ c.primeFactors, p ∣ d) (div : t ∣ u) (proper : t<u)
    (size : 3 ≤ 2^(s+1)*(d*t)) (six : 2^(s+1)*(d*t) ≠ 6) :
    ∃ q r : ℕ, PureSeedExample c (2^s*(d*u)) S q r ∧ 2^(s+1)*(d*t) < min q r := by
  let f := fun w : ℕ => 2^(s+1)*(d*w)
  have dp := Nat.pos_of_mul_pos_right odd.pos
  have inc : f t < f u := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left proper dp) (by positivity)
  have idx {w : ℕ} (hd : w ∣ u) : f w ∈ (2*(2^s*(d*u))).divisors \ (2^s*(d*u)).divisors :=
    oddpart_divisor_gives_index odd (Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ hd,odd.pos.ne'⟩)
  have top : f u = 2*(2^s*(d*u)) := by dsimp [f]; rw [pow_succ]; ring
  have notsix : f u ≠ 6 := by rw [top]; have := D.exponent; omega
  have covered (p : ℕ) (hp : p ∈ c.primeFactors) (w : ℕ) : p ∣ f w :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (cover p hp) _) _
  exact two_covered_indices_force_pair D hc size inc.ne (idx div) (idx (dvd_refl _))
    six notsix le_rfl inc.le (fun p hp => ⟨covered p hp t,covered p hp u⟩)

theorem largest_proper_index_forces_pure_pair {c s d u : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c (2^s*(d*u)) S) (hc : Odd c) (odd : Odd (d*u))
    (cover : ∀ p ∈ c.primeFactors, p ∣ d) (large : 1<u)
    (size : 3 ≤ 2^(s+1)*(d*(u/u.minFac))) (six : 2^(s+1)*(d*(u/u.minFac)) ≠ 6) :
    ∃ q r : ℕ, PureSeedExample c (2^s*(d*u)) S q r ∧
      2^(s+1)*(d*(u/u.minFac)) < min q r :=
  cofactor_index_below_smaller_pure_prime D hc odd cover (Nat.div_dvd_of_dvd (Nat.minFac_dvd u))
    (Nat.div_lt_self (by omega) (Nat.minFac_prime large.ne').one_lt) size six

theorem pair_bound_limits_each_proper_cofactor {c B s d u t : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c (2^s*(d*u)) S) (hc : Odd c) (odd : Odd (d*u))
    (cover : ∀ p ∈ c.primeFactors, p ∣ d)
    (bound : ∀ p r, PureSeedExample c (2^s*(d*u)) S p r → min p r ≤ B)
    (div : t ∣ u) (proper : t<u) : 2^s*d*t ≤ max 3 ((B-1)/2) := by
  by_contra! beyond
  have eq : 2^(s+1)*(d*t)=2*(2^s*d*t) := by rw [pow_succ]; ring
  obtain ⟨q,r,w,big⟩ := cofactor_index_below_smaller_pure_prime D hc odd cover div proper
    (by rw [eq]; omega) (by rw [eq]; omega)
  have cap := bound q r w
  omega

theorem sharp_radical_profile_of_pair_bound {c B s d u : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c (2^s*(d*u)) S) (hc : Odd c) (odd : Odd (d*u))
    (cover : ∀ p ∈ c.primeFactors, p ∣ d)
    (bound : ∀ p r, PureSeedExample c (2^s*(d*u)) S p r → min p r ≤ B) :
    ((max 3 ((B-1)/2))^2 < 2^s*(d*u) → u=1 ∨ u.Prime) ∧
      (1<u → 2^s*d ≤ max 3 ((B-1)/2)) := by
  have bp : 0<2^s*d := Nat.mul_pos (by positivity) (Nat.pos_of_mul_pos_right odd.pos)
  have up := Nat.pos_of_mul_pos_left odd.pos
  have prof := cofactor_profile_of_proper_divisor_bound bp up
    (fun hd lt => pair_bound_limits_each_proper_cofactor D hc odd cover bound hd lt)
  simpa only [Nat.mul_assoc] using prof

/-- For the classical unitary-perfect number 87360 the smaller marked
prime is exactly 5. The two cyclotomic indices in this case are 4 and 12. -/
theorem smaller_prime_sharp_87360 :
    PureSeedExample 1 6 {3,5,7,13} 5 13 ∧
    ∀ p r : ℕ, PureSeedExample 1 6 {3,5,7,13} p r → min p r ≤ 5 := by
  refine ⟨pure_seed_87360,?_⟩
  intro p r w
  obtain ⟨_,_,_,_,_,_,seed,pm,rm,ne,_,_⟩ := w
  simp only [Finset.mem_insert,Finset.mem_singleton] at pm rm
  rcases pm with rfl | rfl | rfl | rfl <;> rcases rm with rfl | rfl | rfl | rfl <;>
    norm_num at *

end Erdos1052.ForcedCore
