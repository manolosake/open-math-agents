import research.erdos1052.FiveDenseSmallSupport

/-!
# Exterior suppliers for the dense small-prime support
-/

namespace Erdos1052.DenseSmallSupport

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem dense_exterior_has_no_small_odd_factor {a e p c : ℕ} {P : Finset ℕ}
    (prime : ∀ r∈P, r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r ∈ P, (r+1)) = 2^(a+1)*5^e*(∏ r ∈ P, r))
    (cutoff : ∀ r≤623, r∈P ↔ r∈denseCore) (binary : a%36=18) (five : e%8=4)
    (mem : p∈P) (external : p∉denseCore) (cp : c.Prime) (c2 : c≠2) (c5 : c≠5)
    (small : c≤623) : ¬c∣p+1 := by
  intro div
  have filled : ∀ c∈denseCore, c∈({13,37,109,313}:Finset ℕ) ∨
      ∃ q∈denseCore, c∣q+1 := by decide +kernel
  apply dense_forbidden_support prime balance cutoff binary five mem
  refine Or.inr ⟨c,cp,c2,c5,div,?_⟩
  by_cases hc : c∈denseCore
  · rcases filled c hc with seeded|⟨q,hq,hdiv⟩
    · exact Or.inr (Or.inr (Or.inl seeded))
    · exact Or.inr (Or.inr (Or.inr ⟨q,hq,hdiv,fun eq => external (eq.symm ▸ hq)⟩))
  · exact Or.inl ⟨small,hc⟩

private theorem dense_large_mod_six {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ r∈P, r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r ∈ P, (r+1)) = 2^(a+1)*5^e*(∏ r ∈ P, r))
    (has11 : 11∈P) (mem : p∈P) (large : 623<p) : p%6=1 := by
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have not2 : p%3≠2 := by
    intro rem
    have same := unique 3 (by decide) (by decide) (by decide) p mem 11 has11 (by omega) (by decide)
    omega
  have not0 : p%3≠0 := by
    intro rem
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p mem).1).mp
      (Nat.dvd_of_mod_eq_zero rem)
    omega
  have mod3 : p%3=1 := by omega
  have odd := Nat.odd_iff.mp ((prime p mem).1.odd_of_ne_two (prime p mem).2)
  have cases : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  exact cases ⟨p%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd p (by decide : 2∣6)).trans odd)
    ((Nat.mod_mod_of_dvd p (by decide : 3∣6)).trans mod3)

private theorem dense_small_cofactor {k : ℕ} (m : k%6=2) (small : k<1248)
    (oddFactors : ∀ c : ℕ, c.Prime → c≠2 → c∣k → c=5) :
    k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ) := by
  have kpos : 0<k := by omega
  obtain ⟨i,j,form⟩ := two_pow_mul_pow_of_odd_primes_eq kpos.ne' oddFactors
  have iBound : i<11 := by
    by_contra! hi
    have lower := Nat.pow_le_pow_right (by decide : 0<2) hi
    change 2048≤2^i at lower
    have upper := Nat.le_of_dvd kpos (form ▸ (dvd_mul_right (2^i) (5^j) : 2^i∣2^i*5^j))
    omega
  have jBound : j<5 := by
    by_contra! hj
    have lower := Nat.pow_le_pow_right (by decide : 0<5) hj
    change 3125≤5^j at lower
    have upper := Nat.le_of_dvd kpos (form ▸ (dvd_mul_left (5^j) (2^i) : 5^j∣2^i*5^j))
    omega
  have data : ∀ i : Fin 11, ∀ j : Fin 5, 2^i.val*5^j.val%6=2 → 2^i.val*5^j.val<1248 →
      2^i.val*5^j.val∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ) := by
    decide +kernel
  have h := data ⟨i,iBound⟩ ⟨j,jBound⟩ (form ▸ m) (form ▸ small)
  change 2^i*5^j∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ) at h
  rwa [form]

set_option maxRecDepth 14000 in
private theorem dense_exterior_supplier_of_seed_exclusion {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (mem : q∈P) (large : 623<q)
    (forbidTwo : ¬q∣2^a+1) (forbidFive : ¬q∣1+5^e) :
    ∃ p∈P, ∃ k : ℕ, p+1=q*k ∧ k%6=2 ∧
      (k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ) ∨ 1250≤k) := by
  have pp := (prime q mem).1
  have rhs : q∣2^(a+1)*5^e*(∏ p ∈ P, p) :=
    (Finset.dvd_prod_of_mem (fun p => p) mem).mul_left _
  rw [←balance] at rhs
  rcases pp.dvd_mul.mp rhs with seed|simple
  · rcases pp.dvd_mul.mp seed with two|fiveSeed
    · exact (forbidTwo two).elim
    · exact (forbidFive fiveSeed).elim
  obtain ⟨p,hp,k,eq⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp simple
  have primeP := (prime p hp).1
  have oddP := Nat.odd_iff.mp (primeP.odd_of_ne_two (prime p hp).2)
  have qOdd := Nat.odd_iff.mp (pp.odd_of_ne_two (prime q mem).2)
  have kEven : k%2=0 := by
    have mod := congrArg (fun x : ℕ => x%2) eq
    change (p+1)%2=(q*k)%2 at mod
    rw [Nat.mul_mod q k 2,qOdd] at mod
    omega
  have positive : 0<k := by
    by_contra! z
    have hz : k=0 := by omega
    simp [hz] at eq
  have largeP : 623<p := by
    have lb := Nat.mul_le_mul_left q (by omega : 2≤k)
    omega
  have has11 : 11∈P := (cutoff 11 (by decide)).mpr (by decide)
  have qSix := dense_large_mod_six prime balance has11 mem large
  have pSix := dense_large_mod_six prime balance has11 hp largeP
  have mod := congrArg (fun x : ℕ => x%6) eq
  change (p+1)%6=(q*k)%6 at mod
  rw [Nat.mul_mod q k 6,qSix] at mod
  have m : k%6=2 := by omega
  refine ⟨p,hp,k,eq,m,?_⟩
  by_cases largeK : 1248≤k
  · exact Or.inr (by omega)
  · left
    refine dense_small_cofactor m (by omega) ?_
    intro c cp c2 cd
    by_contra c5
    have half : k=2*(k/2) := by omega
    have cd2 : c∣k/2 := (cp.dvd_mul.mp (half ▸ cd)).resolve_left
      (fun h => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp h))
    have bound := Nat.le_of_dvd (by omega : 0<k/2) cd2
    have ext : p∉denseCore := fun h => by
      have sz := (by decide : ∀ r∈denseCore, r≤623) p h
      omega
    have gives : c∣p+1 := eq ▸ dvd_mul_of_dvd_right cd q
    exact (dense_exterior_has_no_small_odd_factor prime balance cutoff binary five hp ext cp c2 c5
      (by omega)) gives

set_option maxRecDepth 14000 in
theorem dense_exterior_simple_supplier {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (seedTwo : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1)
    (seedFive : ∀ p, p.Prime → p≠2 → p∣1+5^e → p%24=1)
    (mem : q∈P) (large : 623<q) (residue : q%12=7) :
    ∃ p∈P, ∃ k : ℕ, p+1=q*k ∧ k%6=2 ∧
      (k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ) ∨ 1250≤k) := by
  have pp := (prime q mem).1
  have forbidTwo : ¬q∣2^a+1 := by
    intro d
    rcases seedTwo q pp d with h|h|h <;> omega
  have forbidFive : ¬q∣1+5^e := by
    intro d
    have eq := seedFive q pp (prime q mem).2 d
    have smaller := Nat.mod_mod_of_dvd q (by decide : 12∣24)
    omega
  exact dense_exterior_supplier_of_seed_exclusion prime balance cutoff binary five mem large forbidTwo forbidFive

set_option maxRecDepth 14000 in
theorem dense_three_large_suppliers {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (seedTwo : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1)
    (seedFive : ∀ p, p.Prime → p≠2 → p∣1+5^e → p%24=1) :
    ∀ q∈({4999,5119,12799}:Finset ℕ), q∈P →
      ∃ p∈P, q∣p+1 ∧
        (q=4999 → 6248749≤p) ∧
        (q=5119 → p=2620927 ∨ p=4095199 ∨ 6398749≤p) ∧
        (q=12799 → p=639949 ∨ 15998749≤p) := by
  intro q hq mem
  have shape : ∀ q∈({4999,5119,12799}:Finset ℕ), 623<q ∧ q%12=7 := by decide +kernel
  obtain ⟨p,hp,k,eq,_,kind⟩ := dense_exterior_simple_supplier prime balance cutoff binary five
    seedTwo seedFive mem (shape q hq).1 (shape q hq).2
  refine ⟨p,hp,⟨k,eq⟩,?_⟩
  rcases kind with finite|large
  · have cert : ∀ q∈({4999,5119,12799}:Finset ℕ), ∀ k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ),
        (q=5119 ∧ (k=512 ∨ k=800)) ∨ (q=12799 ∧ k=50) ∨
        ∃ d∈({7,11,13,17,19,29,31,37,43,53,61,71,73,109,347,389,503,743}:Finset ℕ),
          1<d ∧ d<q*k-1 ∧ d∣q*k-1 := by
      decide +kernel
    have eqp : q*k-1=p := by omega
    rcases cert q hq k finite with ⟨rfl,k0|k0⟩|⟨rfl,k0⟩|⟨d,_,one,less,div⟩
    · subst k
      omega
    · subst k
      omega
    · subst k
      omega
    · rw [eqp] at less div
      rcases (Nat.dvd_prime (prime p hp).1).mp div with first|last <;> omega
  · refine ⟨?_,?_,?_⟩
    · intro h
      subst q
      omega
    · intro h
      subst q
      omega
    · intro h
      subst q
      omega


private theorem dense_order_divides_twice {p b a k : ℕ} (seed : p∣1+b^a) :
    orderOf ((b:ZMod p)^k) ∣ 2*a := by
  have cast := (ZMod.natCast_eq_zero_iff (1+b^a) p).mpr seed
  push_cast at cast
  have neg : (b:ZMod p)^a = -1 := by linear_combination cast
  have square : (b:ZMod p)^(2*a)=1 := by
    rw [mul_comm,pow_mul,neg]
    norm_num
  apply orderOf_dvd_of_pow_eq_one
  rw [←pow_mul,mul_comm,pow_mul,square,one_pow]

private theorem dense_no_1249_binary {a : ℕ} (excluded : ¬13∣a) : ¬1249∣2^a+1 := by
  intro seed
  have order : orderOf ((2:ZMod 1249)^12)=13 := by
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    simpa using (orderOf_eq_prime_pow (p:=13) (n:=0) (x:=(2:ZMod 1249)^12)
      (by decide +kernel) (by decide +kernel))
  have seed' : 1249∣1+2^a := by rwa [Nat.add_comm 1 (2^a)]
  have div := dense_order_divides_twice (p:=1249) (b:=2) (a:=a) (k:=12) seed'
  change orderOf ((2:ZMod 1249)^12) ∣ 2*a at div
  rw [order] at div
  rcases (by decide : Nat.Prime 13).dvd_mul.mp div with left|right
  · exact (by decide : ¬13∣2) left
  · exact excluded right

private theorem dense_no_1249_five {e : ℕ} (level : e%8=4) : ¬1249∣1+5^e := by
  intro seed
  have order : orderOf ((5:ZMod 1249)^39)=16 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p:=2) (n:=3) (x:=(5:ZMod 1249)^39)
      (by decide +kernel) (by decide +kernel)
  have div := dense_order_divides_twice (p:=1249) (b:=5) (a:=e) (k:=39) seed
  change orderOf ((5:ZMod 1249)^39) ∣ 2*e at div
  rw [order] at div
  omega

set_option maxRecDepth 14000 in
theorem dense_1249_simple_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (excluded : ¬13∣a) (mem : 1249∈P) :
    ∃ p∈P, 1249∣p+1 ∧ (p=24979 ∨ p=159871 ∨ p=639487 ∨ p=999199 ∨ 1561249≤p) := by
  obtain ⟨p,hp,k,eq,_,kind⟩ := dense_exterior_supplier_of_seed_exclusion prime balance
    cutoff binary five mem (by decide) (dense_no_1249_binary excluded) (dense_no_1249_five five)
  refine ⟨p,hp,⟨k,eq⟩,?_⟩
  rcases kind with finite|large
  · have cert : ∀ k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ),
        k=20 ∨ k=128 ∨ k=512 ∨ k=800 ∨
          ∃ d∈({7,11,17,53,97,163,197}:Finset ℕ), 1<d ∧ d<1249*k-1 ∧ d∣1249*k-1 := by
      decide +kernel
    have eqp : 1249*k-1=p := by omega
    rcases cert k finite with rfl|rfl|rfl|rfl|⟨d,_,lo,hi,div⟩
    · omega
    · omega
    · omega
    · omega
    · rw [eqp] at hi div
      rcases (Nat.dvd_prime (prime p hp).1).mp div with first|last <;> omega
  · omega

end Erdos1052.DenseSmallSupport
