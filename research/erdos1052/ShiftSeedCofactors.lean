import research.erdos1052.PrimitiveSeedOrders
import research.erdos1052.CoreHitDeficit

/-!
# Which seed primes can occur in a shift divisible by a fixed odd prime?

For an odd prime t dividing q+1, deleting all powers of t from the
exponent a preserves the full q-adic valuation of 2^a+1. Thus any
marked prime with such a shift is at most 2^(ordCompl[t] a)+1. The
argument applies to the shifts in both branches of @DPS0340's reduction.
-/

namespace Erdos1052.ForcedCore

theorem odd_extension_seed_prime_iff {x k q : ℕ} (prime : q.Prime) (odd : Odd k)
    (cop : k.Coprime (q-1)) : q ∣ x^k+1 ↔ q ∣ x+1 := by
  let : Fact q.Prime := ⟨prime⟩
  constructor
  · intro div
    have z0 := (ZMod.natCast_eq_zero_iff (x^k+1) q).mpr div
    push_cast at z0
    have neg : (x:ZMod q)^k = -1 := eq_neg_of_add_eq_zero_left z0
    let z := -(x:ZMod q)
    have pow : z^k=1 := by dsimp [z]; rw [odd.neg_pow,neg,neg_neg]
    have nz : z≠0 := by
      intro zero
      rw [zero,zero_pow odd.pos.ne'] at pow
      exact zero_ne_one pow
    have divides := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr pow) (ZMod.orderOf_dvd_card_sub_one nz)
    rw [cop.gcd_eq_one] at divides
    have ez := orderOf_eq_one_iff.mp (Nat.dvd_one.mp divides)
    change -(x:ZMod q)=1 at ez
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -ez
  · exact fun h => h.trans (by simpa using odd.nat_add_dvd_pow_add_pow (x := x) (y := 1))

theorem odd_extension_seed_valuation {x k q : ℕ} (prime : q.Prime) (qodd : Odd q)
    (odd : Odd k) (cop : k.Coprime (q-1)) (clean : ¬q ∣ k) :
    (x^k+1).factorization q=(x+1).factorization q := by
  let : Fact q.Prime := ⟨prime⟩
  by_cases base : q ∣ x+1
  · have no : ¬q ∣ x := by
      intro h
      exact prime.not_dvd_one ((Nat.dvd_add_right h).mp base)
    have val := padicValNat.pow_add_pow qodd (x := x) (y := 1) base no odd
    simpa only [one_pow,← Nat.factorization_def _ prime,Nat.factorization_eq_zero_of_not_dvd clean,
      Nat.add_zero] using val
  · have no := mt (odd_extension_seed_prime_iff prime odd cop).mp base
    rw [Nat.factorization_eq_zero_of_not_dvd no,Nat.factorization_eq_zero_of_not_dvd base]

private theorem shift_prime_coprime_predecessor {t q : ℕ} (ht : t.Prime) (odd : Odd t)
    (hq : 1<q) (hit : t ∣ 1+q) : t.Coprime (q-1) := by
  apply ht.coprime_iff_not_dvd.mpr
  intro same
  have dv := Nat.dvd_sub hit same
  rw [show 1+q-(q-1)=2 by omega] at dv
  exact odd.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp dv ▸ dvd_refl _)

theorem shift_seed_prime_and_valuation {a t q : ℕ} (ht : t.Prime) (todd : Odd t)
    (hq : q.Prime) (qodd : Odd q) (shift : t ∣ 1+q) :
    (q ∣ 2^a+1 ↔ q ∣ 2^(ordCompl[t] a)+1) ∧
      (2^a+1).factorization q=(2^(ordCompl[t] a)+1).factorization q := by
  let b := ordCompl[t] a
  let k := t^(a.factorization t)
  have split : b*k=a := (Nat.mul_comm b k).trans (Nat.ordProj_mul_ordCompl_eq_self a t)
  have kop : k.Coprime (q-1) := (shift_prime_coprime_predecessor ht todd hq.one_lt shift).pow_left _
  have no : ¬q ∣ k := by
    intro div
    have eq := (Nat.prime_dvd_prime_iff_eq hq ht).mp (hq.dvd_of_dvd_pow div)
    have self : q ∣ 1+q := eq ▸ shift
    exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_refl q)).mp self)
  have exp : (2^b)^k=2^a := by rw [← pow_mul,split]
  exact ⟨exp ▸ odd_extension_seed_prime_iff hq (todd.pow : Odd k) kop,
    exp ▸ odd_extension_seed_valuation hq qodd (todd.pow : Odd k) kop no⟩

theorem shift_seed_bound {a t q : ℕ} (ht : t.Prime) (todd : Odd t)
    (hq : q.Prime) (qodd : Odd q) (shift : t ∣ 1+q) (seed : q ∣ 2^a+1) :
    q ≤ 2^(ordCompl[t] a)+1 :=
  Nat.le_of_dvd (by positivity) ((shift_seed_prime_and_valuation ht todd hq qodd shift).1.mp seed)

theorem core_hit_seed_cofactor_bound {a c p r : ℕ} (hc : Odd c) (pp : p.Prime) (rp : r.Prime)
    (po : Odd p) (ro : Odd r) (seeds : p*r ∣ 2^a+1)
    (hit : ¬Nat.Coprime (1+p) c ∨ ¬Nat.Coprime (1+r) c) :
    ∃ t ∈ c.primeFactors, (t ∣ 1+p ∨ t ∣ 1+r) ∧ min p r ≤ 2^(ordCompl[t] a)+1 := by
  obtain ⟨t,mem,sh⟩ := core_hit_prime hc hit
  obtain ⟨ht,tc,_⟩ := Nat.mem_primeFactors.mp mem
  have odd := hc.of_dvd_nat tc
  refine ⟨t,mem,sh,?_⟩
  rcases sh with h | h
  · exact (min_le_left ..).trans (shift_seed_bound ht odd pp po h ((dvd_mul_right p r).trans seeds))
  · exact (min_le_right ..).trans (shift_seed_bound ht odd rp ro h ((dvd_mul_left r p).trans seeds))

theorem prime_power_core_hit_bound {a t e p r : ℕ} (ht : t.Prime) (todd : Odd t)
    (pp : p.Prime) (rp : r.Prime) (po : Odd p) (ro : Odd r) (seeds : p*r ∣ 2^a+1)
    (hit : ¬Nat.Coprime (1+p) (t^e) ∨ ¬Nat.Coprime (1+r) (t^e)) :
    min p r ≤ 2^(ordCompl[t] a)+1 := by
  obtain ⟨u,mem,_,bound⟩ := core_hit_seed_cofactor_bound todd.pow pp rp po ro seeds hit
  obtain ⟨up,div,_⟩ := Nat.mem_primeFactors.mp mem
  have eq := (Nat.prime_dvd_prime_iff_eq up ht).mp (up.dvd_of_dvd_pow div)
  exact eq ▸ bound

theorem fixed_shift_seed_bound_is_attained (j : ℕ) :
    5 ∣ 2^(2*3^j)+1 ∧ (2^(2*3^j)+1).factorization 5=1 := by
  have cp : (3:ℕ).Coprime (5-1) := by decide
  have odd : Odd (3:ℕ) := by decide
  have no : ¬5 ∣ 3^j := fun div => (by decide : ¬5 ∣ 3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow div)
  rw [pow_mul]
  exact ⟨(odd_extension_seed_prime_iff (by decide) odd.pow (cp.pow_left j)).mpr (by decide),
    (odd_extension_seed_valuation (by decide) (by decide) odd.pow (cp.pow_left j) no).trans (by decide +kernel)⟩

end Erdos1052.ForcedCore
