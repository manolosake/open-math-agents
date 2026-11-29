import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# Exponent witnesses for the dense small-prime support
-/

namespace Erdos1052.DenseSmallSupport

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def denseCore : Finset ℕ := {3,7,11,13,19,37,79,109,157,313}

def denseShiftObstruction (p : ℕ) : Prop :=
  (p≤623 ∧ p∉denseCore) ∨
  ∃ c : ℕ, c.Prime ∧ c≠2 ∧ c≠5 ∧ c∣p+1 ∧
    ((c≤623 ∧ c∉denseCore) ∨ (c%3=2 ∧ c≠11) ∨
      c∈({13,37,109,313}:Finset ℕ) ∨ ∃ q∈denseCore, c∣q+1 ∧ p≠q)

theorem dense_square_append_digit {p b n bit : ℕ} {x y : ZMod p}
    (old : (b:ZMod p)^n=x) (next : x^2*(b:ZMod p)^bit=y) :
    (b:ZMod p)^(2*n+bit)=y := by
  rw [pow_add,mul_comm 2 n,pow_mul,old,next]

theorem dense_scaled_odd_level {n k d : ℕ} (level : n%(2*k)=k) (positive : 0<k)
    (coprime : Nat.Coprime k d) (odd : Odd d) (dvd : d∣n) :
    n%(2*(k*d))=k*d := by
  have repr : n=k*(2*(n/(2*k))+1) := calc
    n = n%(2*k)+(2*k)*(n/(2*k)) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [level]; ring
  obtain ⟨u,hu⟩ := coprime.symm.dvd_of_dvd_mul_left (repr ▸ dvd)
  have parity : u%2=1 := by
    have mod := congrArg (fun x : ℕ => x%2) hu
    rw [Nat.mul_mod d u 2,Nat.odd_iff.mp odd] at mod
    omega
  have urep : u=2*(u/2)+1 := by omega
  have last : n=k*d+(2*(k*d))*(u/2) := calc
    n = k*(d*u) := by rw [←hu,←repr]
    _ = k*(d*(2*(u/2)+1)) := by rw [←urep]
    _ = _ := by ring
  have p : 0<k*d := Nat.mul_pos positive odd.pos
  rw [last,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : k*d<2*(k*d))]

theorem dense_forbidden_support {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (mem : r∈P) (bad : denseShiftObstruction r) : False := by
  obtain ⟨close,_,unique,blockTwo,_,_,_,blockFive⟩ := facts prime (hK5 e) balance
  have single5 {c : ℕ} (h : c≠5) : c∉({5}:Finset ℕ) := fun t => h (Finset.mem_singleton.mp t)
  have known (p : ℕ) (hp : p∈denseCore) : p∈P :=
    (cutoff p ((by decide +kernel : ∀ p∈denseCore, p≤623) p hp)).mpr hp
  rcases bad with ⟨small,absent⟩|⟨c,cp,c2,c5,div,reason⟩
  · exact absent ((cutoff r small).mp mem)
  have cMem := close c cp c2 (single5 c5) r mem div
  rcases reason with ⟨small,absent⟩|⟨mod,not11⟩|seeded|⟨q,hq,used,different⟩
  · exact absent ((cutoff c small).mp cMem)
  · have same := unique 3 (by decide) (by decide) (by decide) c cMem 11 (known 11 (by decide))
      (by omega) (by decide)
    exact not11 same
  · have twoSeed : (1+2^18)∣1+2^a := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=18) binary
    have fiveSeed : (1+5^4)∣1+5^e := one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) five
    simp only [Finset.mem_insert,Finset.mem_singleton] at seeded
    rcases seeded with rfl|rfl|rfl|rfl
    · exact blockTwo 13 cp c2 (single5 c5)
        (by simpa only [Nat.add_comm 1 (2^a)] using (by decide : 13∣1+2^18).trans twoSeed) r mem div
    · exact blockTwo 37 cp c2 (single5 c5)
        (by simpa only [Nat.add_comm 1 (2^a)] using (by decide : 37∣1+2^18).trans twoSeed) r mem div
    · exact blockTwo 109 cp c2 (single5 c5)
        (by simpa only [Nat.add_comm 1 (2^a)] using (by decide : 109∣1+2^18).trans twoSeed) r mem div
    · exact blockFive 313 cp c2 (single5 c5) ((by decide : 313∣1+5^4).trans fiveSeed) r mem div
  · exact different (unique c cp c2 (single5 c5) r mem q (known q hq) div used)

end Erdos1052.DenseSmallSupport
