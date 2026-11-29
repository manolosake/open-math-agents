import research.erdos1052.FiveOddDeepShifts
import Mathlib.Data.ZMod.Basic

/-! Parity of the simple prime support in the odd binary branch. -/

namespace Erdos1052.ForcedCore

theorem five_odd_deep_support_even {a e : ℕ} {P : Finset ℕ}
    (ares : a%6=1) (eeven : Even e) (three : 3∈P)
    (prime : ∀ p∈P, p.Prime)
    (no2mod3 : ∀ p∈P,p%3≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p)) :
    Even P.card := by
  have six : (2^6:ℕ) ≡ 1 [MOD 9] := by decide
  have aeq : a = 6*(a/6)+1 := by omega
  have binaryResidue : (2^a+1)%9 = 3 := by
    have power := ((six.pow (a/6)).mul_right 2).add_right 1
    have m : (2^a+1) ≡ 3 [MOD 9] := by
      conv_lhs => rw [aeq,pow_add,pow_mul]
      simpa using power
    exact m
  let u := (2^a+1)/3
  have binary : 2^a+1=3*u := by dsimp [u]; omega
  have ures : u%3=1 := by dsimp [u]; omega
  have cast_one (n : ℕ) (hn : n%3=1) : (n:ZMod 3)=1 := by
    have m := congrArg (fun i : ℕ => (i:ZMod 3)) (Nat.mod_add_div n 3)
    push_cast at m
    have zero : (3:ZMod 3)=0 := by decide
    simpa [hn,zero] using m.symm
  have rest (p : ℕ) (hp : p∈P.erase 3) : (p:ZMod 3)=1 := by
    have mem := Finset.mem_of_mem_erase hp
    have uneq := (Finset.mem_erase.mp hp).1
    have nonzero : p%3≠0 := by
      intro zero
      exact uneq (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p mem)).mp
        (Nat.dvd_of_mod_eq_zero zero)).symm)
    exact cast_one p (by have := no2mod3 p mem; omega)
  have splitP : insert 3 (P.erase 3)=P := Finset.insert_erase three
  have missing : 3∉P.erase 3 := Finset.notMem_erase 3 P
  have primeProduct : (∏ p∈P,p)=3*(∏ p∈P.erase 3,p) := by
    nth_rewrite 1 [←splitP]
    rw [Finset.prod_insert missing]
  have reduced : u*(1+5^e)*(∏ p∈P,(p+1)) =
      2^(a+1)*5^e*(∏ p∈P.erase 3,p) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    simpa only [binary,primeProduct,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using balance
  have lower : (∏ p∈P.erase 3,(p:ZMod 3))=1 := by
    calc
      _ = ∏ _ ∈ P.erase 3, (1:ZMod 3) := Finset.prod_congr rfl rest
      _ = 1 := Finset.prod_const_one
  have upper : (∏ p∈P,((p:ZMod 3)+1)) = (2:ZMod 3)^(P.erase 3).card := by
    calc
      _ = ((3:ZMod 3)+1)*(∏ p∈P.erase 3,((p:ZMod 3)+1)) := by
        nth_rewrite 1 [←splitP]
        rw [Finset.prod_insert missing]
        simp only [Nat.cast_ofNat]
      _ = ∏ _ ∈ P.erase 3, (2:ZMod 3) := by
        rw [show (3:ZMod 3)+1=1 by decide,one_mul]
        apply Finset.prod_congr rfl
        intro p hp
        rw [rest p hp]
        norm_num
      _ = _ := Finset.prod_const 2
  have evenPower (n : ℕ) (hn : Even n) : (2:ZMod 3)^n=1 := by
    obtain ⟨k,hk⟩ := hn
    rw [hk,←two_mul,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
  have ap1 : Even (a+1) := by use (a+1)/2; omega
  have fives : (5:ZMod 3)^e=1 := by
    rw [show (5:ZMod 3)=2 by decide,evenPower e eeven]
  have ringEquation := congrArg (fun n : ℕ => (n:ZMod 3)) reduced
  push_cast at ringEquation
  rw [cast_one u ures,evenPower (a+1) ap1,fives,lower,upper] at ringEquation
  rw [show ((1:ZMod 3)+1)=2 by decide] at ringEquation
  have twoPower : (2:ZMod 3)^P.card=1 := by
    rw [←Finset.card_erase_add_one three,pow_succ]
    simpa [mul_comm] using ringEquation
  rcases Nat.even_or_odd P.card with ev|od
  · exact ev
  · obtain ⟨k,hk⟩ := od
    rw [hk,pow_add,evenPower (2*k) (by use k; omega),one_mul] at twoPower
    exact False.elim ((by decide : (2:ZMod 3)≠1) twoPower)

end Erdos1052.ForcedCore
