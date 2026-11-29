import research.erdos1052.FiveTerminalBudgets

/-!
# A third supplier in the terminal-13 branch

If the supplier p of q has neither seed as a source, a new simple prime
must contribute p. Its cofactor is two modulo six, with further exclusions
from the occupied slots at 7, 13, q and p.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts mod_four_of_dvd_one_add_pow_even)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem terminal_pow_residue {p j : ℕ} {b : ZMod p} {period : ℕ}
    (cycle : b^period=1) : b^j = b^(j%period) := by
  calc
    _ = b^(j%period+period*(j/period)) := congrArg (fun k : ℕ => b^k) (Nat.mod_add_div j period).symm
    _ = _ := by rw [pow_add,pow_mul,cycle,one_pow,mul_one]

set_option maxRecDepth 12000 in
theorem five_terminal_229_unseeded {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) : ¬229∣2^a+1 ∧ ¬229∣1+5^e := by
  constructor
  · intro d
    have z := (ZMod.natCast_eq_zero_iff (2^a+1) 229).mpr d
    push_cast at z
    rw [terminal_pow_residue (show (2:ZMod 229)^76=1 by decide +kernel)] at z
    have test : ∀ i : Fin 76, (2:ZMod 229)^i.val+1=0 → i.val=38 := by decide +kernel
    have h := test ⟨a%76,Nat.mod_lt _ (by decide)⟩ z
    change a%76=38 at h
    exact (five_terminal_binary_sieve prime balance low terminal).2.2 (by omega)
  · intro d
    have z := (ZMod.natCast_eq_zero_iff (1+5^e) 229).mpr d
    push_cast at z
    rw [terminal_pow_residue (show (5:ZMod 229)^114=1 by decide +kernel)] at z
    have test : ∀ i : Fin 114, 1+(5:ZMod 229)^i.val=0 → i.val=57 := by decide +kernel
    have h := test ⟨e%114,Nat.mod_lt _ (by decide)⟩ z
    change e%114=57 at h
    omega

theorem five_terminal_unseeded_of_mod_four {a e p : ℕ} (pa : p.Prime) (two : p≠2)
    (evenA : Even a) (evenE : Even e) (mod4 : p%4=3) :
    ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  exact ⟨fun d => by
    have bad := mod_four_of_dvd_one_add_pow_even pa two evenA
      (by simpa only [Nat.add_comm 1 (2^a)] using d : p∣1+2^a)
    omega,fun d => by have bad := mod_four_of_dvd_one_add_pow_even pa two evenE d; omega⟩

theorem five_terminal_next_supplier {a e p q cut : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (terminal : e%4=2) (hq : q∈P) (hp : p∈P) (pmin : 13<p) (qmin : 5<q)
    (qlt : q<p) (hcut : cut∈P) (cut_le : cut≤p) (qcut : q∣cut+1)
    (only : ∀ r ∈ P, 3∣r+1 → r=q)
    (noTwo : ¬p∣2^a+1) (noFive : ¬p∣1+5^e) :
    ∃ r ∈ P, p<r ∧ ∃ k : ℕ, r+1=p*k ∧ k%6=2 ∧
      ¬7∣k ∧ ¬13∣k ∧ ¬q∣k ∧ ¬p∣k ∧
      (∀ c : ℕ, c.Prime → c%3=2 → c≠2 → c≠5 → ¬c∣k) ∧
      (∀ c t : ℕ, c.Prime → c≠2 → c≠5 → t∈P → t≤p → c∣t+1 → ¬c∣k) := by
  obtain ⟨pp,p2⟩ := prime p hp
  have p5 : p ∉ ({5}:Finset ℕ) := by
    intro h
    have eq := Finset.mem_singleton.mp h
    omega
  have rhs : p ∣ 2^(a+1)*5^e*(∏ s ∈ P, s) :=
    (Finset.dvd_prod_of_mem (fun s => s) hp).mul_left _
  rw [←balance] at rhs
  rcases pp.dvd_mul.mp rhs with seed | prod
  · rcases pp.dvd_mul.mp seed with bin|five
    · exact (noTwo bin).elim
    · exact (noFive five).elim
  obtain ⟨r,hr,rd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp prod
  obtain ⟨rp,r2⟩ := prime r hr
  obtain ⟨k,hk⟩ := rd
  have rOdd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  have pOdd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have kEven : k%2=0 := by
    have d := (Nat.mul_mod p k 2).symm.trans (hk ▸ (show (r+1)%2=0 by omega))
    rw [pOdd] at d
    omega
  have positive : 0<k := by
    by_contra! hz
    simp [show k=0 by omega] at hk
  have large : p<r := by
    have big := Nat.mul_le_mul_left p (show 2≤k by omega)
    omega
  have mod3 {s : ℕ} (hs : s ∈ P) (hs3 : 3<s) (hsq : q<s) : s%3=1 := by
    have pos : s%3≠0 := fun h => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime s hs).1).mp
        (Nat.dvd_of_mod_eq_zero h)
      omega
    have occupied : ¬3∣s+1 := fun d => by
      have eq := only s hs d
      omega
    omega
  have pm := mod3 hp (by omega) qlt
  have rm := mod3 hr (by omega) (by omega)
  have km : k%3=2 := by
    have d := (Nat.mul_mod p k 3).symm.trans (hk ▸ (show (r+1)%3=2 by omega))
    rw [pm] at d
    omega
  have k6 : k%6=2 := by
    have test : ∀ i : Fin 6, i.val%2=0 → i.val%3=2 → i.val=2 := by decide
    exact test ⟨k%6,Nat.mod_lt _ (by decide)⟩
      ((Nat.mod_mod_of_dvd k (by decide : 2∣6)).trans kEven)
      ((Nat.mod_mod_of_dvd k (by decide : 3∣6)).trans km)
  obtain ⟨close,_,unique,_,_,square,fromFive,blocked⟩ := facts prime (hK5 e) balance
  have seed13 := five_terminal_seed_thirteen terminal
  have mem13 := fromFive 13 (by decide) (by decide) (by decide) seed13
  have shift {c : ℕ} (d : c∣k) : c∣r+1 := hk ▸ dvd_mul_of_dvd_right d p
  have spent (c t : ℕ) (cp : c.Prime) (c2 : c≠2) (c5 : c≠5) (ht : t∈P)
      (small : t≤p) (div : c∣t+1) : ¬c∣k := fun d => by
    have same := unique c cp c2 (fun h => c5 (Finset.mem_singleton.mp h)) r hr t ht (shift d) div
    omega
  have exQ : ¬q∣k := spent q cut (prime q hq).1 (prime q hq).2 (by omega) hcut cut_le qcut
  refine ⟨r,hr,large,k,hk,k6,?_,?_,exQ,?_,?_,spent⟩
  · intro d
    have same := unique 7 (by decide) (by decide) (by decide) r hr 13 mem13 (shift d) (by decide)
    omega
  · exact fun d => blocked 13 (by decide) (by decide) (by decide) seed13 r hr (shift d)
  · intro d
    exact square p pp p2 p5 r hr (hk ▸ Nat.mul_dvd_mul_left p d)
  · intro c cp c3 c2 c5 d
    have mem := close c cp c2 (fun h => c5 (Finset.mem_singleton.mp h)) r hr (shift d)
    have eq := only c mem (by omega)
    exact exQ (eq ▸ d)

private theorem binary_seed_needs_order_prime {p a d m : ℕ}
    (dp : d.Prime) (d2 : d≠2) (no : ¬d∣a)
    (period : (2:ZMod p)^(d*m)=1) (short : (2:ZMod p)^m≠1) : ¬p∣2^a+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr div
  push_cast at z
  have neg : (2:ZMod p)^a = -1 := by linear_combination z
  have unity : (2:ZMod p)^(2*a)=1 := by rw [mul_comm,pow_mul,neg]; norm_num
  have aorder := orderOf_dvd_iff_pow_eq_one.mpr unity
  have od : ¬d∣orderOf (2:ZMod p) := fun h => by
    rcases dp.dvd_mul.mp (h.trans aorder) with bad|bad
    · exact d2 ((Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp bad)
    · exact no bad
  have cop := (Nat.coprime_or_dvd_of_prime dp _).resolve_right od
  have short_dvd : orderOf (2:ZMod p)∣m :=
    cop.symm.dvd_of_dvd_mul_left (orderOf_dvd_iff_pow_eq_one.mpr period)
  exact short (orderOf_dvd_iff_pow_eq_one.mp short_dvd)

private theorem five_seed_odd_cycle {p e m : ℕ} (evenE : Even e) (odd : Odd m)
    (period : (5:ZMod p)^(2*m)=1) (distinct : (-1:ZMod p) ≠ 1) : ¬p∣1+5^e := by
  intro d
  have z := (ZMod.natCast_eq_zero_iff (1+5^e) p).mpr d
  push_cast at z
  have neg : (5:ZMod p)^e = -1 := by linear_combination z
  have exponent : 2*(e/2)=e := by have := Nat.even_iff.mp evenE; omega
  apply distinct
  calc
    _ = ((5:ZMod p)^e)^m := by rw [neg,odd.neg_one_pow]
    _ = ((5:ZMod p)^(2*m))^(e/2) := by
      rw [←pow_mul,←pow_mul]
      congr 1
      calc
        e*m = (2*(e/2))*m := by rw [exponent]
        _ = (2*m)*(e/2) := by ring
    _ = 1 := by rw [period,one_pow]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_first_third_unseeded {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2)
    (names : r=859 ∨ r=457 ∨ r=34261 ∨ r=6007) :
    ¬r∣2^a+1 ∧ ¬r∣1+5^e := by
  obtain ⟨noThree,_,noNineteen⟩ := five_terminal_binary_sieve prime balance low terminal
  have evenA := Nat.even_iff.mpr (by omega : a%2=0)
  have evenE := Nat.even_iff.mpr (by omega : e%2=0)
  rcases names with rfl|rfl|rfl|rfl
  · exact five_terminal_unseeded_of_mod_four (by norm_num) (by decide) evenA evenE (by decide)
  · refine ⟨binary_seed_needs_order_prime (d:=19) (m:=4) (by decide) (by decide)
      noNineteen (by decide +kernel) (by decide +kernel),?_⟩
    intro d
    have z := (ZMod.natCast_eq_zero_iff (1+5^e) 457).mpr d
    push_cast at z
    have neg : (5:ZMod 457)^e = -1 := by linear_combination z
    have half : Odd (e/2) := Nat.odd_iff.mpr (by omega)
    have hz : ((5:ZMod 457)^e)^(2*19) = ((5:ZMod 457)^(4*19))^(e/2) := by
      rw [←pow_mul,←pow_mul]
      congr 1
      omega
    rw [neg,(show Even (2*19:ℕ) by decide).neg_one_pow,
      (show (5:ZMod 457)^(4*19)=-1 by decide +kernel),half.neg_one_pow] at hz
    exact (by decide : (1:ZMod 457)≠ -1) hz
  · exact ⟨binary_seed_needs_order_prime (d:=3) (m:=11420) (by decide) (by decide)
      noThree (by decide +kernel) (by decide +kernel),
      five_seed_odd_cycle (m:=2855) evenE (by decide) (by decide +kernel) (by decide)⟩
  · exact five_terminal_unseeded_of_mod_four (by norm_num) (by decide) evenA evenE (by decide)

end Erdos1052.ForcedCore
