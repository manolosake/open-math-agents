import research.erdos1052.FiveTerminalSmallPaths
import research.erdos1052.FiveOddSupplierEdges
import research.erdos1052.FiveDeepBinarySupplier

/-!
# Sharper suppliers in the deep odd-exponent branch

The fifteen compulsory primes leave no room for an extra prime up to 85.
The contributions to six small primes are already occupied. These
restrictions leave large gaps in the possible suppliers of 499 and 313.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem simple_product_lt {a e : ℕ} {P D : Finset ℕ} (sub : D⊆P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ D, (p+1)) < 2*(∏ p ∈ D, p) := by
  let T := P \ D
  have hs : (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) = ∏ p ∈ P, (p+1) := Finset.prod_sdiff sub
  have hp : (∏ p ∈ T, p)*(∏ p ∈ D, p) = ∏ p ∈ P, p := Finset.prod_sdiff sub
  have hle : (∏ p ∈ T, p) ≤ ∏ p ∈ T, (p+1) := Finset.prod_le_prod' fun p _ => by omega
  have hpos : 0 < (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  by_contra! bad
  have upper : 2*(∏ p ∈ P, p) ≤ ∏ p ∈ P, (p+1) := by
    calc
      _ = (∏ p ∈ T, p)*(2*(∏ p ∈ D, p)) := by rw [←hp]; ring
      _ ≤ (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := Nat.mul_le_mul hle bad
      _ = _ := hs
  have strict : 2^a*5^e < (2^a+1)*(1+5^e) := by
    calc
      2^a*5^e < (2^a+1)*5^e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ (2^a+1)*(1+5^e) := Nat.mul_le_mul_left _ (by omega)
  have contra : 2^(a+1)*5^e*(∏ p ∈ P, p) < (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    calc
      _ = (2^a*5^e)*(2*(∏ p ∈ P, p)) := by rw [pow_succ]; ring
      _ ≤ (2^a*5^e)*(∏ p ∈ P, (p+1)) := Nat.mul_le_mul_left _ upper
      _ < _ := Nat.mul_lt_mul_of_pos_right strict (hs ▸ hpos)
  exact (Nat.lt_irrefl _) (balance ▸ contra)

set_option maxRecDepth 12000 in
theorem five_odd_core_small_primes {a e : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P) :
    ∀ p ≤ 85, p ∈ P ↔ p ∈ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) := by
  intro p small
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  change p ∈ P ↔ p ∈ D
  refine ⟨fun hp => ?_,fun h => core h⟩
  by_contra absent
  have grew : insert p D ⊆ P := Finset.insert_subset hp core
  have bound := simple_product_lt grew balance
  rw [Finset.prod_insert absent,Finset.prod_insert absent,
    show (∏ q ∈ D, (q+1)) = 264110109208461967360000000 by decide +kernel,
    show (∏ q ∈ D, q) = 133597401152914293061087803 by decide +kernel] at bound
  omega

theorem five_shift_exclusions_of_small_residues {a e r k q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p≤197 → p%3≠2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hr : r ∈ P) (size : 313 < r) (eq : r+1=q*k) :
    ∀ c ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197} : Finset ℕ), ¬c∣k := by
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have candidates : ∀ c ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197} : Finset ℕ), c.Prime ∧ c≠2 ∧ c≠5 ∧
      ((∃ t∈D, t ≤ 313 ∧ c∣t+1) ∨ (c ≤ 85 ∧ c∉D) ∨ (c≤197 ∧ c%3=2)) := by decide +kernel
  intro c hc div
  obtain ⟨cp,c2,c5,obs⟩ := candidates c hc
  have p5 : c∉({5}:Finset ℕ) := fun h => c5 (Finset.mem_singleton.mp h)
  have supplies : c∣r+1 := eq ▸ dvd_mul_of_dvd_right div q
  rcases obs with ⟨t,ht,small,old⟩|⟨small,absent⟩|bad
  · have same := unique c cp c2 p5 r hr t (core ht) supplies old
    omega
  · exact absent ((five_odd_core_small_primes balance core c small).mp (close c cp c2 p5 r hr supplies))
  · exact no2mod3 c (close c cp c2 p5 r hr supplies) bad.1 bad.2

theorem five_odd_shift_exclusions {a e r k q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hr : r ∈ P) (size : 313 < r) (eq : r+1=q*k) :
    ∀ c ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197} : Finset ℕ), ¬c∣k :=
  five_shift_exclusions_of_small_residues prime balance (fun p hp _ => no2mod3 p hp) core hr size eq

theorem certified_cofactor {p k cutoff first : ℕ} {D C : Finset ℕ}
    (kp : (p*k-1).Prime) (rem : k%6=2) (excluded : ∀ d∈D, ¬d∣k)
    (certificate : ∀ i : Fin cutoff, i.val%6=2 → (∀ d∈D, ¬d∣i.val) →
      i.val=first ∨ ∃ d∈C, 1<d ∧ d<p*i.val-1 ∧ d∣p*i.val-1) :
    k=first ∨ cutoff≤k := by
  by_cases small : k<cutoff
  · rcases certificate ⟨k,small⟩ rem excluded with hit|⟨d,_,lo,hi,div⟩
    · exact Or.inl hit
    · change d < p*k-1 at hi
      change d ∣ p*k-1 at div
      rcases (Nat.dvd_prime kp).mp div with one | all <;> omega
  · exact Or.inr (by omega)

set_option maxRecDepth 12000 in
private theorem table_499 {k : ℕ} (kp : (499*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=2 ∨ 206≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5,7,11,13,17,23,61}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
private theorem table_313 {k : ℕ} (kp : (313*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=8 ∨ 50≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5,11}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
theorem table_997 {k : ℕ} (kp : (997*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=2 ∨ 122≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5,47,61,79,127}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
private theorem table_2503 {k : ℕ} (kp : (2503*k-1).Prime) (m : k%6=2)
    (out : ∀ d ∈ ({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) : k=0 ∨ 8≤k := by
  apply certified_cofactor (D:={7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}) (C:={5}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
theorem five_two_supplier_gaps_of_small_residues {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p≤197 → p%3≠2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hr : r ∈ P) (shift : r+1=q*k) (m : k%6=2) :
    (q=499 → r=997 ∨ 102793≤r) ∧ (q=313 → r=2503 ∨ 15649≤r) := by
  have rp : (q*k-1).Prime := (show r=q*k-1 by omega) ▸ (prime r hr).1
  have lower := Nat.mul_le_mul_left q (show 2≤k by omega)
  constructor
  · intro h
    subst q
    have exc := five_shift_exclusions_of_small_residues prime balance no2mod3 core hr (by omega) shift
    rcases table_499 rp m exc with eq|large <;> omega
  · intro h
    subst q
    have exc := five_shift_exclusions_of_small_residues prime balance no2mod3 core hr (by omega) shift
    rcases table_313 rp m exc with eq|large <;> omega

set_option maxRecDepth 12000 in
theorem five_odd_deep_two_gaps {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hr : r ∈ P) (shift : r+1=q*k) (m : k%6=2) :
    (q=499 → r=997 ∨ 102793≤r) ∧ (q=313 → r=2503 ∨ 15649≤r) :=
  five_two_supplier_gaps_of_small_residues prime balance (fun p hp _ => no2mod3 p hp) core hr shift m

theorem five_power_order_divisor {q b a v : ℕ} (prime : q.Prime) (odd : q≠2)
    (factor : q ∣ b^a+1) (div : 2^v ∣ a) : 2^(v+1) ∣ q-1 := by
  have : Fact q.Prime := ⟨prime⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have neg_one_ne : (-1:ZMod q) ≠ 1 := by
    intro eq
    have zero : ((2:ℕ):ZMod q)=0 := by push_cast; linear_combination -eq
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp zero))
  have zero := (ZMod.natCast_eq_zero_iff (b^a+1) q).mpr factor
  push_cast at zero
  obtain ⟨m,hm⟩ := div
  have hx : ((b:ZMod q)^m)^(2^v) = -1 := by
    rw [← pow_mul,mul_comm,←hm]
    linear_combination zero
  have hx0 : (b:ZMod q)^m ≠ 0 := by
    intro h
    rw [h,zero_pow (pow_ne_zero _ (by norm_num))] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have h1 : ¬ ((b:ZMod q)^m)^(2^v)=1 := by rw [hx]; exact neg_one_ne
  have h2 : ((b:ZMod q)^m)^(2^(v+1))=1 := by rw [pow_succ,pow_mul,hx]; norm_num
  rw [← orderOf_eq_prime_pow h1 h2]
  exact ZMod.orderOf_dvd_card_sub_one hx0

private theorem odd_deep_neither_seed {a e p : ℕ} (odd : Odd a) (deep : 2^9∣e)
    (fixed : p=997 ∨ p=2503) : ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  have tail : p.Prime ∧ p≠2 ∧ ¬2^10∣p-1 := by
    rcases fixed with rfl|rfl <;> decide +kernel
  obtain ⟨pp,p2,small⟩ := tail
  refine ⟨?_,fun h => small (five_power_order_divisor pp p2
    (by simpa only [Nat.add_comm 1 (5^e)] using h : p∣5^e+1) deep)⟩
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  rcases fixed with rfl|rfl
  · have eq : ((2:ZMod 997)^a)^166 = ((2:ZMod 997)^166)^a := by
      rw [←pow_mul,←pow_mul,mul_comm]
    rw [neg,(show Even (166:ℕ) by decide).neg_one_pow,
      (show (2:ZMod 997)^166=-1 by decide +kernel),odd.neg_one_pow] at eq
    exact (by decide : (1:ZMod 997)≠ -1) eq
  · have eq : ((2:ZMod 2503)^a)^1251 = ((2:ZMod 2503)^1251)^a := by
      rw [←pow_mul,←pow_mul,mul_comm]
    rw [neg,(show Odd (1251:ℕ) by decide).neg_one_pow,
      (show (2:ZMod 2503)^1251=1 by decide +kernel),one_pow] at eq
    exact (by decide : (-1:ZMod 2503)≠ 1) eq

set_option maxRecDepth 12000 in
theorem five_odd_deep_next_for_small_supplier {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (deep : 2^9∣e) (hp : p∈P) (fixed : p=997 ∨ p=2503) :
    ∃ r ∈ P, ∃ k : ℕ, r+1=p*k ∧ k%6=2 ∧
      (p=997 → r=1993 ∨ 121633≤r) ∧ (p=2503 → 20023≤r) := by
  obtain ⟨noTwo,noFive⟩ := odd_deep_neither_seed odd deep fixed
  have pp := (prime p hp).1
  have rhs : p ∣ 2^(a+1)*5^e*(∏ s ∈ P, s) :=
    (Finset.dvd_prod_of_mem (fun s => s) hp).mul_left _
  rw [←balance] at rhs
  rcases pp.dvd_mul.mp rhs with d|d
  · rcases pp.dvd_mul.mp d with bin|five
    · exact (noTwo bin).elim
    · exact (noFive five).elim
  obtain ⟨r,hr,rd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp d
  have pmin : 313<p := by rcases fixed with h|h <;> omega
  have lo := Nat.le_of_dvd (by omega : 0<r+1) rd
  obtain ⟨k,eq⟩ := rd
  have rc := (prime r hr).1
  have r3 : r%3≠0 := fun h => by
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rc).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have mod3 : r%3=1 := by have := no2mod3 r hr; omega
  have oddR := Nat.odd_iff.mp (rc.odd_of_ne_two (prime r hr).2)
  have residues : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  have r6 := residues ⟨r%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2∣6)).trans oddR)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣6)).trans mod3)
  change r%6=1 at r6
  have p6 : p%6=1 := by rcases fixed with rfl|rfl <;> decide
  have collect : (p%6*(k%6))%6=(r+1)%6 := (Nat.mul_mod _ _ _).symm.trans (eq ▸ rfl)
  rw [p6] at collect
  have km : k%6=2 := by omega
  have large : 313<r := by rcases fixed with h|h <;> omega
  have exc := five_odd_shift_exclusions prime balance no2mod3 core hr large eq
  have rprime : (p*k-1).Prime := (show r=p*k-1 by omega) ▸ rc
  refine ⟨r,hr,k,eq,km,?_,?_⟩
  · intro h
    subst p
    rcases table_997 rprime km exc with first|more <;> omega
  · intro h
    subst p
    rcases table_2503 rprime km exc with first|more <;> omega

theorem odd_binary_blocked_by_period {p a m : ℕ} (period : (2:ZMod p)^m=1)
    (odd : Odd m) (different : (-1:ZMod p)≠1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have eq : ((2:ZMod p)^a)^m = ((2:ZMod p)^m)^a := by rw [←pow_mul,←pow_mul,mul_comm]
  rw [neg,odd.neg_one_pow,period,one_pow] at eq
  exact different eq

theorem odd_binary_blocked_by_negative_even_power {p a m : ℕ} (period : (2:ZMod p)^m= -1)
    (even : Even m) (odd : Odd a) (different : (1:ZMod p)≠ -1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have eq : ((2:ZMod p)^a)^m = ((2:ZMod p)^m)^a := by rw [←pow_mul,←pow_mul,mul_comm]
  rw [neg,even.neg_one_pow,period,odd.neg_one_pow] at eq
  exact different eq

set_option maxRecDepth 12000 in
theorem five_odd_exterior_of_seed_exclusion {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (noFive : ∀ c∈({61,73,103,127,199}:Finset ℕ), ¬c∣1+5^e) :
    ∀ c ∈ ({61,73,103,127,199}:Finset ℕ), ∃ r ∈ P, r ∉ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ∧
      c∣r+1 ∧ (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r) := by
  let E : Finset ℕ := {61,73,103,127,199}
  let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
  have data : ∀ c∈E, c∈D ∧ c.Prime ∧ c≠2 ∧ 61 ≤ c ∧ c ≤ 199 ∧ c%6=1 := by decide +kernel
  have outside : ∀ r∈D, ∀ c∈E, ¬c∣r+1 := by decide +kernel
  have noBinary : ∀ c∈E, ¬c∣2^a+1 := by
    intro c mem
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact odd_binary_blocked_by_negative_even_power (m:=30) (by decide +kernel) (by decide) odd (by decide)
    · exact odd_binary_blocked_by_period (m:=9) (by decide +kernel) (by decide) (by decide)
    · exact odd_binary_blocked_by_period (m:=51) (by decide +kernel) (by decide) (by decide)
    · exact odd_binary_blocked_by_period (m:=7) (by decide +kernel) (by decide) (by decide)
    · exact odd_binary_blocked_by_period (m:=99) (by decide +kernel) (by decide) (by decide)
  intro c mem
  obtain ⟨cD,cp,c2,lo,hi,c6⟩ := data c mem
  have rhs : c ∣ 2^(a+1)*5^e*(∏ s ∈ P, s) :=
    (Finset.dvd_prod_of_mem (fun s => s) (core cD)).mul_left _
  rw [←balance] at rhs
  rcases cp.dvd_mul.mp rhs with d|d
  · rcases cp.dvd_mul.mp d with bin|five
    · exact (noBinary c mem bin).elim
    · exact (noFive c mem five).elim
  obtain ⟨r,hr,rd⟩ := (Prime.dvd_finsetProd_iff cp.prime _).mp d
  have external : r∉D := fun h => outside r h c mem rd
  have rp := (prime r hr).1
  have cr := Nat.le_of_dvd (by omega : 0<r+1) rd
  obtain ⟨k,eq⟩ := rd
  have mod3 : r%3=1 := by
    have neq : r%3≠0 := fun h => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have := no2mod3 r hr
    omega
  have oddR := Nat.odd_iff.mp (rp.odd_of_ne_two (prime r hr).2)
  have residues : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  have r6 := residues ⟨r%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2∣6)).trans oddR)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣6)).trans mod3)
  change r%6=1 at r6
  have collect : (c%6*(k%6))%6=(r+1)%6 := (Nat.mul_mod _ _ _).symm.trans (eq ▸ rfl)
  rw [c6] at collect
  have km : k%6=2 := by omega
  have rp' : (c*k-1).Prime := (show r=c*k-1 by omega) ▸ rp
  have smallValid : ∀ c∈E, (c*2-1).Prime → 313<c*2-1 := by decide +kernel
  have largeR : 313 < r := by
    by_cases h : k=2
    · subst k
      have big := smallValid c mem rp'
      omega
    · have big := Nat.mul_le_mul lo (show 8≤k by omega)
      omega
  have exc := five_odd_shift_exclusions prime balance no2mod3 core hr largeR eq
  have check : ∀ c∈E, ∀ i : Fin 20, i.val%6=2 →
      (∀ d∈({7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣i.val) → (c*i.val-1).Prime →
      (c=61 → 8 ≤ i.val) ∧ (c=73 → 20 ≤ i.val) ∧ (c=103 → 8 ≤ i.val) ∧
      (c=127 → 20 ≤ i.val) ∧ (c=199 → 2 ≤ i.val) := by decide +kernel
  refine ⟨r,hr,external,⟨k,eq⟩,?_,?_,?_,?_,?_⟩
  all_goals
    intro h
    by_cases small : k < 20
    · obtain ⟨b61,b73,b103,b127,b199⟩ := check c mem ⟨k,small⟩ km exc rp'
      first
      | have lb : 8≤k := b61 h; subst c; omega
      | have lb : 20≤k := b73 h; subst c; omega
      | have lb : 8≤k := b103 h; subst c; omega
      | have lb : 20≤k := b127 h; subst c; omega
      | have lb : 2≤k := b199 h; subst c; omega
    · subst c
      omega

set_option maxRecDepth 12000 in
theorem five_odd_deep_required_exterior {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (deep : 2^9∣e) :
    ∀ c ∈ ({61,73,103,127,199}:Finset ℕ), ∃ r ∈ P, r ∉ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ∧
      c∣r+1 ∧ (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r) := by
  apply five_odd_exterior_of_seed_exclusion prime balance no2mod3 core odd
  intro c hc div
  have data : ∀ c∈({61,73,103,127,199}:Finset ℕ), c.Prime ∧ c≠2 ∧ c≤199 := by decide +kernel
  obtain ⟨cp,c2,hi⟩ := data c hc
  have order : 1024∣c-1 := five_power_order_divisor cp c2
    (by simpa only [Nat.add_comm 1 (5^e)] using div : c∣5^e+1) deep
  have primePos := cp.two_le
  have low := Nat.le_of_dvd (by omega : 0<c-1) order
  omega

end Erdos1052.ForcedCore
