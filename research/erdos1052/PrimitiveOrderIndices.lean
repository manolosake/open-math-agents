import research.erdos1052.PrimitiveSeedOrders
import proofs.«Erdos977.erdos_977.variants.schinzel»

/-!
# The exact exceptional orders for primitive support primes

The base-two Bang–Zsigmondy theorem for indices at least seven is the
existing OMA977.zsigmondy of @sebastianbachmaier, merged in project
PR 3563. @JamesSlash also used it in the project solution to mo-383878.
We use that proof directly and check the small indices. A primitive
prime for an index of the seed belongs to the core or to the simple
support. The only possible exceptional indices are 6 and the orders
of 2 at the core primes. In particular, an index divisible by every
core prime always supplies a pure support prime unless it equals 6.

A. S. Bang (1886); for the classical theorem see Glasby, Lübeck,
Niemeyer and Praeger, https://doi.org/10.1017/S1446788715000269.
-/

namespace Erdos1052.ForcedCore

private theorem two_order_four : orderOf (2 : ZMod 5)=4 := by
  apply (orderOf_eq_iff (by decide : 0<4)).mpr
  refine ⟨by decide,?_⟩
  intro j hj hp
  interval_cases j <;> decide

private theorem complete_small_primitive_orders {i : ℕ} (hi : 1 < i) (six : i≠6) :
    ∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q)=i := by
  by_cases large : 7 ≤ i
  · exact OMA977.zsigmondy i large
  have cases : i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨3,by decide,orderOf_eq_prime (by decide) (by decide)⟩
  · exact ⟨7,by decide,orderOf_eq_prime (by decide) (by decide)⟩
  · exact ⟨5,by decide,two_order_four⟩
  · let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact ⟨31,by decide,orderOf_eq_prime (by decide +kernel) (by decide +kernel)⟩

theorem primitive_order_two_iff {i : ℕ} (hi : 1 < i) :
    (∃ q : ℕ, q.Prime ∧ orderOf (2 : ZMod q)=i) ↔ i≠6 := by
  refine ⟨?_,complete_small_primitive_orders hi⟩
  rintro ⟨q,hq,ord⟩ rfl
  have divides : q ∣ 2^6-1 := by
    let : Fact q.Prime := ⟨hq⟩
    exact OMA977.two_pow_dvd_of_orderOf ord
  have mem : q ∈ (63:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,divides,by decide⟩
  have table : (63:ℕ).primeFactors={3,7} := by decide +kernel
  rw [table] at mem
  rcases Finset.mem_insert.mp mem with rfl | rest
  · have o : orderOf (2:ZMod 3)=2 := orderOf_eq_prime (by decide) (by decide)
    omega
  · obtain rfl := Finset.mem_singleton.mp rest
    have o : orderOf (2:ZMod 7)=3 := orderOf_eq_prime (by decide) (by decide)
    omega

noncomputable def coreOrders (c : ℕ) : Finset ℕ :=
  c.primeFactors.image fun p => orderOf (2:ZMod p)

theorem exact_order_new_index_divides_seed {a i q : ℕ} (ha : 0<a) (hq : q.Prime)
    (idx : i ∈ (2*a).divisors \ a.divisors) (ord : orderOf (2:ZMod q)=i) : q ∣ 2^a+1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨inNew,notOld⟩ := Finset.mem_sdiff.mp idx
  have divides := (Nat.mem_divisors.mp inNew).1
  have no : ¬ i ∣ a := fun h => notOld (Nat.mem_divisors.mpr ⟨h,ha.ne'⟩)
  have square : ((2:ZMod q)^a)^2=1 := by
    rw [← pow_mul,Nat.mul_comm a 2]
    exact orderOf_dvd_iff_pow_eq_one.mp (ord ▸ divides)
  have ne : (2:ZMod q)^a ≠ 1 := fun e => no (ord ▸ orderOf_dvd_iff_pow_eq_one.mpr e)
  have neg := (sq_eq_one_iff.mp square).resolve_left ne
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [neg,neg_add_cancel])

theorem new_index_has_prime_of_exact_order {a i : ℕ} (ha : 0<a)
    (idx : i ∈ (2*a).divisors \ a.divisors) (six : i≠6) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^a+1 ∧ orderOf (2:ZMod q)=i := by
  have idxp := Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp idx).1
  have neither : i≠1 := by
    rintro rfl
    exact (Finset.mem_sdiff.mp idx).2 (Nat.mem_divisors.mpr ⟨one_dvd _,ha.ne'⟩)
  obtain ⟨q,prime,ord⟩ := (primitive_order_two_iff (by omega : 1 < i)).mpr six
  exact ⟨q,prime,exact_order_new_index_divides_seed ha prime idx ord,ord⟩

theorem index_beyond_core_orders_has_support {a c i : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) (idx : i ∈ (2*a).divisors \ a.divisors) (six : i≠6) (outside : i ∉ coreOrders c) :
    ∃ q ∈ seedSupport a S, orderOf (2:ZMod q)=i ∧ i ∣ q-1 ∧ i<q := by
  have idxp := Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp idx).1
  obtain ⟨q,prime,seed,ord⟩ := new_index_has_prime_of_exact_order ha idx six
  let : Fact q.Prime := ⟨prime⟩
  have qd := OMA977.dvd_sub_one_of_orderOf ord idxp
  have qp := prime.one_lt
  have le := Nat.le_of_dvd (by omega : 0<q-1) qd
  have nc : ¬q ∣ c := fun div => outside (Finset.mem_image.mpr
    ⟨q,Nat.mem_primeFactors.mpr ⟨prime,div,H.core_pos.ne'⟩,ord⟩)
  have qne : q≠2 := fun h => (exponent_seed_odd ha).not_two_dvd_nat (h ▸ seed)
  have mem := seed_forced_prime H (Finset.empty_subset _) (dvd_refl (2^a+1)) prime (by omega) nc
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left seed _) _)
  exact ⟨q,Finset.mem_filter.mpr ⟨mem,seed⟩,ord,qd,by omega⟩

theorem index_covering_core_avoids_core_orders {i c : ℕ} (hi : 0 < i)
    (cover : ∀ p ∈ c.primeFactors, p ∣ i) : i ∉ coreOrders c := by
  intro mem
  obtain ⟨p,pm,ord⟩ := Finset.mem_image.mp mem
  have hp := (Nat.mem_primeFactors.mp pm).1
  let : Fact p.Prime := ⟨hp⟩
  have pd := (cover p pm).trans (OMA977.dvd_sub_one_of_orderOf ord hi)
  have pos := hp.one_lt
  have le := Nat.le_of_dvd (by omega : 0<p-1) pd
  omega

theorem covered_index_has_pure_support {a c i : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) (hc : Odd c) (idx : i ∈ (2*a).divisors \ a.divisors) (six : i≠6)
    (cover : ∀ p ∈ c.primeFactors, p ∣ i) :
    ∃ q ∈ pureSeedSupport c a S, orderOf (2:ZMod q)=i ∧ i<q := by
  have ip := Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp idx).1
  obtain ⟨q,qS,ord,div,big⟩ := index_beyond_core_orders_has_support H ha idx six
    (index_covering_core_avoids_core_orders ip cover)
  have pure := shift_coprime_of_index_cover hc (by omega : 1<q) div cover
  exact ⟨q,Finset.mem_filter.mpr ⟨qS,pure⟩,ord,big⟩

theorem two_covered_indices_force_pair {a c B i j : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (hB : 3≤B) (diff : i≠j)
    (first : i ∈ (2*a).divisors \ a.divisors) (second : j ∈ (2*a).divisors \ a.divisors)
    (sixI : i≠6) (sixJ : j≠6) (largeI : B ≤ i) (largeJ : B ≤ j)
    (core : ∀ p ∈ c.primeFactors, p ∣ i ∧ p ∣ j) :
    ∃ q r : ℕ, PureSeedExample c a S q r ∧ B < min q r := by
  have ha : 0<a := by have := D.exponent; omega
  obtain ⟨q,qU,qo,qi⟩ := covered_index_has_pure_support (D.completion hc) ha hc first sixI
    fun p hp => (core p hp).1
  obtain ⟨r,rU,ro,rj⟩ := covered_index_has_pure_support (D.completion hc) ha hc second sixJ
    fun p hp => (core p hp).2
  have ne : q≠r := by rintro rfl; exact diff (qo.symm.trans ro)
  exact ⟨q,r,pure_example_of_distinct_seeds D hc qU rU ne (by omega) (by omega),
    lt_min (largeI.trans_lt qi) (largeJ.trans_lt rj)⟩

end Erdos1052.ForcedCore
