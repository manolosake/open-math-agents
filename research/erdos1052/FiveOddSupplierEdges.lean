import research.erdos1052.FiveOddMandatoryPrimes

/-!
# Suppliers of the compulsory primes 499 and 313

The dyadic seed can contain 499 only when 83 divides its exponent. The
desk's divisor sieve excludes this, and even exponents exclude 499 from
the five-power seed. The prime 313 is supplied by that seed precisely on
the four-modulo-eight branch. On the deep dyadic branch it requires
another simple prime at least 2503.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts three_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul mod_four_of_dvd_one_add_pow_even)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem exp_cycle {q d : ℕ} {x : ZMod q} (period : x^d=1) (j : ℕ) :
    x^j=x^(j%d) := by
  calc
    x^j = x^(j%d+d*(j/d)) := congrArg (fun i : ℕ => x^i) (Nat.mod_add_div j d).symm
    _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]

private theorem odd_source {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (mem : q ∈ P) (large : 4<q) (q6 : q%6=1)
    (no2 : ¬q ∣ 2^a+1) (no5 : ¬q ∣ 1+5^e) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=2 := by
  have qp := (prime q mem).1
  have rhs : q ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) :=
    (Finset.dvd_prod_of_mem (fun p => p) mem).mul_left _
  rw [← balance] at rhs
  rcases qp.dvd_mul.mp rhs with seeds | shifts
  · rcases qp.dvd_mul.mp seeds with d | d
    · exact (no2 d).elim
    · exact (no5 d).elim
  obtain ⟨p,hp,div⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp shifts
  obtain ⟨pp,p2⟩ := prime p hp
  have p3 : p≠3 := by
    intro eq
    subst p
    have bound := Nat.le_of_dvd (by decide : 0<3+1) div
    omega
  have p0 : p%3≠0 := fun z => p3
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)).symm)
  have no3 := (facts prime (hK5 e) balance).2.2.2.1 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd)) p hp
  have par := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have p6 : p%6=1 := by
    have one : p%3=1 := by omega
    have table : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
    exact table ⟨p%6,Nat.mod_lt _ (by decide)⟩
      ((Nat.mod_mod_of_dvd p (by decide : 2∣6)).trans par)
      ((Nat.mod_mod_of_dvd p (by decide : 3∣6)).trans one)
  obtain ⟨k,eq⟩ := div
  have mul6 : (p+1)%6=(q%6*(k%6))%6 := by rw [eq,Nat.mul_mod]
  rw [q6] at mul6
  exact ⟨p,hp,k,eq,by omega⟩

set_option maxRecDepth 8192 in
theorem five_odd_499_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (even_e : Even e) (a_sieve : ∀ d, d ∣ a → d%6=1) (mem : 499 ∈ P) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=499*k ∧ k%6=2 ∧ (p=997 ∨ 12973≤p) := by
  have no2 : ¬499 ∣ 2^a+1 := by
    intro div
    have zero := (ZMod.natCast_eq_zero_iff (2^a+1) 499).mpr div
    push_cast at zero
    rw [exp_cycle (show (2:ZMod 499)^166=1 by decide +kernel) a] at zero
    have tab : ∀ i : Fin 166, (2:ZMod 499)^i.val+1=0 → i.val=83 := by decide +kernel
    have residue := tab ⟨a%166,Nat.mod_lt _ (by decide)⟩ zero
    have contradiction := a_sieve 83 (by change a%166=83 at residue; omega)
    norm_num at contradiction
  have no5 : ¬499 ∣ 1+5^e := by
    intro div
    have impossible := mod_four_of_dvd_one_add_pow_even (by decide : Nat.Prime 499)
      (by decide) even_e div
    norm_num at impossible
  obtain ⟨p,hp,k,eq,mod6⟩ := odd_source prime balance odd mem (by decide) (by decide) no2 no5
  refine ⟨p,hp,k,eq,mod6,?_⟩
  have repr : 499*k-1=p := by omega
  by_cases lt : k<26
  · have cert : ∀ i : Fin 26, i.val%6=2 → (499*i.val-1).Prime → i.val=2 := by
      decide +kernel
    have result := cert ⟨k,lt⟩ mod6 (repr.symm ▸ (prime p hp).1)
    exact Or.inl (by change k=2 at result; omega)
  · exact Or.inr (by omega)

private theorem double_divisor {d e : ℕ} (pos : 0<d) (div : d ∣ e)
    (exclude : e%(2*d)≠d) : 2*d ∣ e := by
  obtain ⟨k,rfl⟩ := div
  rcases Nat.even_or_odd k with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact ⟨i,by ring⟩
  · exfalso
    apply exclude
    rw [show d*(2*i+1)=d+2*d*i by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : d<2*d)]

theorem five_odd_exponent_levels {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_e : Even e) (mem : 103 ∈ P)
    (sieve : ∀ d, 3≤d → d≤283 → d≠4 → e%(2*d)≠d) : e%8=4 ∨ 512 ∣ e := by
  have not2 : e%4≠2 := by
    intro terminal
    have d13 : 13 ∣ 1+5^e := (show 13 ∣ 1+5^2 by decide).trans
      (one_add_pow_dvd_of_odd_mul (e0:=2) terminal)
    exact (facts prime (hK5 e) balance).2.2.2.2.2.2.2 13 (by decide) (by decide)
      (by decide) d13 103 mem (by decide)
  have start := double_divisor (d:=2) (by decide) (even_iff_two_dvd.mp even_e) not2
  by_cases four : e%8=4
  · exact Or.inl four
  have h8 := double_divisor (d:=4) (by decide) start four
  have lift (d : ℕ) (h : 8≤d ∧ d≤256) (hd : d ∣ e) : 2*d ∣ e :=
    double_divisor (by omega) hd (sieve d (by omega) (by omega) (by omega))
  have h16 := lift 8 (by decide) h8
  have h32 := lift 16 (by decide) h16
  have h64 := lift 32 (by decide) h32
  have h128 := lift 64 (by decide) h64
  have h256 := lift 128 (by decide) h128
  exact Or.inr (lift 256 (by decide) h256)

set_option maxRecDepth 8192 in
theorem five_odd_313_sources {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (mem : 313 ∈ P) :
    (e%8=4 → ∀ p ∈ P, ¬313 ∣ p+1) ∧
    (512 ∣ e → ∃ p ∈ P, ∃ k : ℕ, p+1=313*k ∧ k%6=2 ∧ 2503≤p) := by
  constructor
  · intro four
    have seed : 313 ∣ 1+5^e := (show 313 ∣ 1+5^4 by decide).trans
      (one_add_pow_dvd_of_odd_mul (e0:=4) four)
    exact (facts prime (hK5 e) balance).2.2.2.2.2.2.2 313 (by decide) (by decide) (by decide) seed
  · intro deep
    have no5 : ¬313 ∣ 1+5^e := by
      intro div
      have zero := (ZMod.natCast_eq_zero_iff (1+5^e) 313).mpr div
      push_cast at zero
      have zero8 : e%8=0 := by omega
      rw [exp_cycle (show (5:ZMod 313)^8=1 by decide) e,zero8,pow_zero] at zero
      exact (by decide : (1:ZMod 313)+1≠0) zero
    have no2 : ¬313 ∣ 2^a+1 := by
      intro div
      have zero := (ZMod.natCast_eq_zero_iff (2^a+1) 313).mpr div
      push_cast at zero
      rw [exp_cycle (show (2:ZMod 313)^156=1 by decide +kernel) a] at zero
      have tab : ∀ i : Fin 156, (2:ZMod 313)^i.val+1=0 → i.val=78 := by decide +kernel
      have residue := tab ⟨a%156,Nat.mod_lt _ (by decide)⟩ zero
      have par := Nat.odd_iff.mp odd
      change a%156=78 at residue
      omega
    obtain ⟨p,hp,k,eq,mod6⟩ := odd_source prime balance odd mem (by decide) (by decide) no2 no5
    refine ⟨p,hp,k,eq,mod6,?_⟩
    have cannot : k≠2 := by
      intro two
      have value : p=625 := by omega
      have bad := value ▸ (prime p hp).1
      exact (by decide : ¬ Nat.Prime 625) bad
    omega

end Erdos1052.ForcedCore
