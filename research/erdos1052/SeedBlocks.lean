import research.erdos1052.PureSeedCounts

/-!
# Distinct seed primes from a chain of odd exponent multipliers

Write a=d·k₁⋯kᵣ with each kᵢ odd and greater than one. Increasing the
exponent by one such multiplier makes the old seed divide the new seed,
with quotient at least 2^d+1. If 2^d+1 exceeds the core times the
product of primes up to B, each of the r+1 resulting factors supplies
a different support prime above B. Squarefreeness away from the core
ensures that the same large prime cannot be used twice.
-/

namespace Erdos1052.ForcedCore

def smallSeedProduct (c B : ℕ) : ℕ := c*supportProd (Nat.primesLE B)

theorem large_seed_divisor_has_large_prime {a c B x : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) (div : x ∣ 2^a+1) (large : smallSeedProduct c B < x) :
    ∃ q ∈ S, B<q ∧ q ∣ x := by
  classical
  by_contra none
  have sub : S.filter (· ∣ x) ⊆ Nat.primesLE B := by
    intro q hq
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
    apply Nat.mem_primesLE.mpr
    exact ⟨le_of_not_gt (fun h => none ⟨q,hm,h,hd⟩),(H.primes q hm).1⟩
  have eq := divisor_core_factorization H (div.trans (seed_dvd_core_support H ha))
  have dvd : x ∣ smallSeedProduct c B := by
    conv_lhs => rw [eq]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Finset.prod_dvd_prod_of_subset _ _ id sub)
  have pos : 0<supportProd (Nat.primesLE B) := Finset.prod_pos fun q hq =>
    (Nat.mem_primesLE.mp hq).2.pos
  exact large.not_ge (Nat.le_of_dvd (Nat.mul_pos H.core_pos pos) dvd)

theorem support_seed_square_excluded {a c p : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (mem : p ∈ S) (ho : p ≠ 2) : ¬p*p ∣ 2^a+1 := by
  intro square
  have no := seed_odd_budget (H := H) (K := 2^a+1) (Finset.empty_subset S) (dvd_refl _)
    (H.primes p mem).1 ho
  rw [if_neg (H.primes p mem).2] at no
  apply no
  change p^2 ∣ ((2^a+1)*sigma c)*shifts ∅
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simpa [pow_two] using square) _) _

theorem large_blocks_have_distinct_primes {c a B : ℕ} {S : Finset ℕ}
    (H : Completion a c S) (ha : 0<a) (ho : ∀ q ∈ S, q ≠ 2) (xs : List ℕ)
    (div : xs.prod ∣ 2^a+1) (large : ∀ x ∈ xs, smallSeedProduct c B < x) :
    ∃ D : Finset ℕ, D.card=xs.length ∧ ∀ q ∈ D, q ∈ S ∧ B<q ∧ q ∣ xs.prod := by
  induction xs with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons x xs ih =>
    change x*xs.prod ∣ 2^a+1 at div
    obtain ⟨q,qS,qB,qx⟩ := large_seed_divisor_has_large_prime H ha
      ((dvd_mul_right x xs.prod).trans div) (large x List.mem_cons_self)
    obtain ⟨D,card,props⟩ := ih ((dvd_mul_left xs.prod x).trans div)
      (fun y hy => large y (List.mem_cons_of_mem x hy))
    have out : q ∉ D := by
      intro h
      exact support_seed_square_excluded H qS (ho q qS) ((Nat.mul_dvd_mul qx (props q h).2.2).trans div)
    refine ⟨insert q D,by simp [out,card],?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact ⟨qS,qB,dvd_mul_of_dvd_left qx _⟩
    · exact ⟨(props t h).1,(props t h).2.1,dvd_mul_of_dvd_right (props t h).2.2 _⟩

private theorem odd_exponent_extension {d k : ℕ} (hd : 0<d) (hk : 1<k) (odd : Odd k) :
    ∃ z : ℕ, (2^d+1)*z=2^(d*k)+1 ∧ 2^d+1 ≤ z := by
  let x := 2^d
  have hx : 2 ≤ x := one_lt_pow₀ (by decide : 1<2) hd.ne'
  have div : x+1 ∣ x^k+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x := x) (y := 1)
  obtain ⟨z,hz⟩ := div
  have power := Nat.pow_le_pow_right (by omega : 0<x) (show 3≤k by obtain ⟨u,hu⟩ := odd; omega)
  have square : (x+1)*(x+1) ≤ x^3+1 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hx
    rw [hu]
    ring_nf
    omega
  change ∃ z : ℕ, (x+1)*z=2^(d*k)+1 ∧ x+1≤z
  rw [pow_mul]
  refine ⟨z,hz.symm,?_⟩
  have cmp : (x+1)*(x+1) ≤ (x+1)*z := hz ▸ square.trans (Nat.add_le_add_right power 1)
  exact Nat.le_of_mul_le_mul_left cmp (by omega)

private theorem seed_chain_product (ks : List ℕ) (d : ℕ) (hd : 0<d)
    (factors : ∀ k ∈ ks, 1<k ∧ Odd k) :
    ∃ xs : List ℕ, xs.length=ks.length ∧ (2^d+1)*xs.prod=2^(d*ks.prod)+1 ∧
      ∀ x ∈ xs, 2^d+1≤x := by
  induction ks generalizing d with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons k ks ih =>
    obtain ⟨hk,odd⟩ := factors k List.mem_cons_self
    obtain ⟨z,zeq,zbig⟩ := odd_exponent_extension hd hk odd
    obtain ⟨xs,len,eq,big⟩ := ih (d*k) (Nat.mul_pos hd (by omega)) (fun y hy =>
      factors y (List.mem_cons_of_mem k hy))
    refine ⟨z::xs,by simp [len],?_,?_⟩
    · simpa only [List.prod_cons,← Nat.mul_assoc,zeq] using eq
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact zbig
      · exact (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2)
          (Nat.le_mul_of_pos_right d (by omega : 0<k))) 1).trans (big x h)

theorem odd_exponent_chain_forces_large_seeds {a c B d : ℕ} {S : Finset ℕ}
    (H : Completion a c S) (ha : 0<a) (ho : ∀ q ∈ S, q ≠ 2)
    (ks : List ℕ) (hd : 0<d) (decomp : a=d*ks.prod) (factors : ∀ k ∈ ks, 1<k ∧ Odd k)
    (large : smallSeedProduct c B < 2^d+1) :
    ks.length+1 ≤ ((seedSupport a S).filter (B<·)).card := by
  obtain ⟨xs,len,eq,big⟩ := seed_chain_product ks d hd factors
  have total : ((2^d+1)::xs).prod=2^a+1 := decomp ▸ eq
  have all (x : ℕ) (hx : x ∈ (2^d+1)::xs) : smallSeedProduct c B < x := by
    rcases List.mem_cons.mp hx with rfl | h
    · exact large
    · exact large.trans_le (big x h)
  obtain ⟨T,card,prop⟩ := large_blocks_have_distinct_primes H ha ho ((2^d+1)::xs) (total ▸ dvd_refl _) all
  have sub : T ⊆ (seedSupport a S).filter (B<·) := by
    intro q hq
    obtain ⟨hm,lo,dvd⟩ := prop q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm,total ▸ dvd⟩,lo⟩
  simpa [card,len] using (Finset.card_le_card sub)

theorem large_seed_count_by_pure {a c B : ℕ} {S : Finset ℕ} (H : Completion a c S) (hc : Odd c) :
    ((seedSupport a S).filter (B<·)).card+oddFactorCount (Nat.gcd c (2^a+1))+
      oddFactorCount (Nat.gcd c (sigma c)) ≤ oddFactorCount c+((pureSeedSupport c a S).filter (B<·)).card := by
  classical
  let T := (seedSupport a S).filter (B<·)
  have sub : T ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have bound := core_hit_count_budget H hc sub
  have card := Finset.card_filter_add_card_filter_not (s := T) (fun q => Nat.Coprime (1+q) c)
  have eq : T.filter (fun q => Nat.Coprime (1+q) c) = (pureSeedSupport c a S).filter (B<·) := by
    ext q
    simp [T,pureSeedSupport,and_comm,and_left_comm]
  rw [eq] at card
  change T.card+_+_ ≤ _
  omega

theorem exponent_chain_forces_pure_pair {a c B d : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (hB : 3≤B) (ks : List ℕ) (hd : 0<d)
    (decomp : a=d*ks.prod) (factors : ∀ k ∈ ks, 1<k ∧ Odd k)
    (large : smallSeedProduct c B < 2^d+1)
    (room : oddFactorCount c < ks.length + oddFactorCount (Nat.gcd c (2^a+1)) +
      oddFactorCount (Nat.gcd c (sigma c))) :
    ∃ p r : ℕ, PureSeedExample c a S p r ∧ B < min p r := by
  have raw := odd_exponent_chain_forces_large_seeds (D.completion hc) (by have := D.exponent; omega)
    D.not_two ks hd decomp factors large
  have pure := large_seed_count_by_pure (B := B) (D.completion hc) hc
  exact pure_pair_of_large_card D hc hB (by omega)

end Erdos1052.ForcedCore
