import research.erdos1052.FiveBinaryThirteen
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# The 5-adic origin of the unique supplier of 3

For a = 2 modulo 4, the binary seed contains 5 with valuation
1 + v5(a/2). Removing that power leaves at most one prime 2 modulo 3.
Its presence is determined exactly by the parity of v5(a/2).
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 mod_four_of_dvd_one_add_pow_even)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem low_five_valuation {a : ℕ} (low : a%4=2) :
    (2^a+1).factorization 5 = 1+padicValNat 5 (a/2) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have half : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have single : padicValNat 5 5 = 1 := by rw [←Nat.factorization_def _ Nat.prime_five, Nat.prime_five.factorization_self]
  have val := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1) (by decide)
    (by decide) (by decide) half
  have power : 4^(a/2)=2^a := by rw [show 4=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  rw [one_pow,power,show 4+1=5 by decide,single] at val
  exact (Nat.factorization_def _ Nat.prime_five).trans val

theorem five_low_supplier_parity {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    q ∣ 2^a+1 ↔ Odd (padicValNat 5 (a/2)) := by
  let F := 2^a+1
  let B := ordCompl[5] F
  let v := padicValNat 5 (a/2)
  have ff : F≠0 := by dsimp [F]; positivity
  have clean : ¬5 ∣ B := Nat.not_dvd_ordCompl Nat.prime_five ff
  have part : B ∣ F := Nat.ordCompl_dvd F 5
  have factor : 5^(1+v)*B=F := by
    rw [←show F.factorization 5=1+v from low_five_valuation low]
    exact Nat.ordProj_mul_ordCompl_eq_self F 5
  have expA : 2*(a/2)=a := by omega
  have two := (show 2^2 ≡ 1 [MOD 3] by decide).pow (a/2)
  rw [←pow_mul,expA,one_pow] at two
  have residueF : F%3=2 := by change 2^a%3=1 at two; dsimp [F]; omega
  obtain ⟨_,seed,_,_,square,_,_,_⟩ := facts prime (hK5 e) balance
  have q5 : q≠5 := fun eq => five_absent (eq ▸ hq)
  have noSquare := square q (prime q hq).1 (prime q hq).2
    (fun mem => q5 (Finset.mem_singleton.mp mem))
  have witness {t : ℕ} (dt : t ∣ B) (rm : t%3=2) : q ∣ t := by
    obtain ⟨p,pp,dp,pm⟩ := exists_prime_mod3 t rm
    have df : p ∣ F := (dp.trans dt).trans part
    have p2 : p≠2 := by
      rintro rfl
      have even : 2 ∣ 2^a := dvd_pow_self 2 (by omega : a≠0)
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right even).mp df)
    have p5 : p∉({5}:Finset ℕ) := by
      intro mem
      obtain rfl := Finset.mem_singleton.mp mem
      exact clean (dp.trans dt)
    exact (unique p (seed p pp p2 p5 df) (by omega)) ▸ dp
  have Fmod : (5^(1+v)%3*(B%3))%3=2 := (Nat.mul_mod _ _ 3).symm.trans (factor ▸ residueF)
  have period (k : ℕ) : 5^(2*k)%3=1 := by
    have cert := (show 5^2 ≡ 1 [MOD 3] by decide).pow k
    rw [←pow_mul,one_pow] at cert
    exact cert
  change q ∣ F ↔ Odd v
  rcases Nat.even_or_odd v with ev | od
  · obtain ⟨k,hk⟩ := ev
    have ev' : v=2*k := by omega
    have powM : 5^(1+v)%3=2 := by
      rw [show 1+v=2*k+1 by omega,pow_succ,Nat.mul_mod,period]
    rw [powM] at Fmod
    have bm : B%3=1 := by omega
    refine ⟨fun dq => ?_,fun odd => False.elim (by have := Nat.odd_iff.mp odd; omega)⟩
    have qb : q ∣ B := by
      rw [←factor] at dq
      rcases (prime q hq).1.dvd_mul.mp dq with d | d
      · exact (q5 ((Nat.prime_dvd_prime_iff_eq (prime q hq).1 Nat.prime_five).mp ((prime q hq).1.dvd_of_dvd_pow d))).elim
      · exact d
    obtain ⟨t,bt⟩ := qb
    have tm : t%3=2 := by
      have table : (q%3*(t%3))%3=1 := (Nat.mul_mod _ _ 3).symm.trans (bt ▸ bm)
      rw [qm] at table
      omega
    have tb : t ∣ B := ⟨q,bt.trans (Nat.mul_comm _ _)⟩
    have dqt := witness tb tm
    have bad : q*q ∣ B := bt ▸ Nat.mul_dvd_mul_left q dqt
    exact (noSquare (bad.trans part)).elim
  · refine ⟨fun _ => od,fun _ => ?_⟩
    obtain ⟨k,hk⟩ := od
    have powM : 5^(1+v)%3=1 := by rw [show 1+v=2*(k+1) by omega,period]
    rw [powM] at Fmod
    exact (witness (dvd_refl B) (by omega)).trans part

theorem five_low_supplier_origin {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q)
    (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1) :
    (Odd (padicValNat 5 (a/2)) → q ∣ 2^a+1 ∧ q%4=1 ∧ ∀ p ∈ P, ¬q ∣ p+1) ∧
    (Even (padicValNat 5 (a/2)) → ¬q ∣ 2^a+1 ∧ ∃ p ∈ P, q ∣ p+1) := by
  have iff := five_low_supplier_parity prime five_absent balance low hq qm unique
  obtain ⟨qp,q2⟩ := prime q hq
  constructor
  · intro odd
    have div := iff.mpr odd
    have even : Even a := Nat.even_iff.mpr (by omega)
    have q4 := mod_four_of_dvd_one_add_pow_even qp q2 even
      (by simpa only [Nat.add_comm 1 (2^a)] using div : q ∣ 1+2^a)
    have q5 : q∉({5}:Finset ℕ) := fun h => five_absent ((Finset.mem_singleton.mp h) ▸ hq)
    exact ⟨div,q4,(facts prime (hK5 e) balance).2.2.2.1 q qp q2 q5 div⟩
  · intro ev
    have nt : ¬q ∣ 2^a+1 := fun d => (Nat.not_odd_iff_even.mpr ev) (iff.mp d)
    refine ⟨nt,?_⟩
    have rhs : q ∣ 2^(a+1)*5^e*(∏ p ∈ P, p) :=
      (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left _
    rw [←balance] at rhs
    rcases qp.dvd_mul.mp rhs with d | d
    · rcases qp.dvd_mul.mp d with bin | five
      · exact (nt bin).elim
      · have mod24 := seed5 q qp q2 five
        omega
    · exact (Prime.dvd_finsetProd_iff qp.prime _).mp d

set_option maxRecDepth 8192 in
theorem five_binary13_odd_valuation_forces_29 {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (binary : a%12=6) (hq : q∈P) (qm : q%3=2)
    (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q) (odd : Odd (padicValNat 5 (a/2))) :
    q=29 ∧ a%84=42 := by
  obtain ⟨r,hr,dr,names⟩ := five_binary13_source_choices prime five_absent balance a_min e_min binary
  have div := (five_low_supplier_parity prime five_absent balance (by omega) hq qm unique).mpr odd
  have qp := prime q hq
  have q4 := mod_four_of_dvd_one_add_pow_even qp.1 qp.2 (Nat.even_iff.mpr (by omega : a%2=0))
    (by simpa only [Nat.add_comm 1 (2^a)] using div : q ∣ 1+2^a)
  have eq := unique r hr dr
  have name : q=29 := by rcases names with h|h|h|h|h <;> omega
  refine ⟨name,?_⟩
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) 29).mpr (name ▸ div)
  push_cast at z
  have period : (2:ZMod 29)^28=1 := by decide +kernel
  have eqa : (2:ZMod 29)^a=2^(a%28) := by
    calc
      _ = 2^(a%28+28*(a/28)) := congrArg (fun t : ℕ => (2:ZMod 29)^t) (Nat.mod_add_div a 28).symm
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  rw [eqa] at z
  have tab : ∀ i : Fin 28, (2:ZMod 29)^i.val+1=0 → i.val=14 := by decide +kernel
  have a28 := tab ⟨a%28,Nat.mod_lt _ (by decide)⟩ z
  change a%28=14 at a28
  omega

end Erdos1052.ForcedCore
