import research.erdos1052.FiveTerminalSeedClasses

/-! A cofactor restriction when a power seed supplies the predecessor of the supplier of 3. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_terminal_seeded_supplier_shape {a e p q k : ℕ} {P : Finset ℕ}
    (prime : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ r ∈ P, (r+1)) = 2^(a+1)*5^e*(∏ r ∈ P, r))
    (terminal : e%4=2) (hq : q∈P) (hp : p∈P) (qmin : 5<q)
    (only : ∀ r ∈ P, 3 ∣ r+1 → r=q)
    (shift : p+1=q*k) (residue : k%6=4) (seedClass : p%12=1) :
    k%60=10 ∧ ¬7∣k ∧ ¬13∣k ∧ ¬q∣k ∧
      (∀ r : ℕ, r.Prime → r%3=2 → r≠2 → r≠5 → ¬r∣k) := by
  obtain ⟨close,_,unique,_,_,square,fromFive,noFiveShift⟩ := facts prime (hK5 e) balance
  have seed13 : 13∣1+5^e := five_terminal_seed_thirteen terminal
  have h13 := fromFive 13 (by decide) (by decide) (by decide) seed13
  have lift (r : ℕ) (div : r∣k) : r∣p+1 := shift ▸ dvd_mul_of_dvd_right div q
  have noQ : ¬q∣k := by
    intro div
    exact square q (prime q hq).1 (prime q hq).2
      (fun h => by have := Finset.mem_singleton.mp h; omega) p hp
      (shift ▸ Nat.mul_dvd_mul_left q div)
  have noOther (r : ℕ) (hr : r.Prime) (mod3 : r%3=2) (r2 : r≠2) (r5 : r≠5) : ¬r∣k := by
    intro div
    have mem := close r hr r2 (fun h => r5 (Finset.mem_singleton.mp h)) p hp (lift r div)
    have eq := only r mem (by omega)
    exact noQ (eq ▸ div)
  have cofactor4 : k%4=2 := by
    have qOdd := Nat.odd_iff.mp ((prime q hq).1.odd_of_ne_two (prime q hq).2)
    have hk := (Nat.mul_mod q k 4).symm.trans (shift ▸ (show (p+1)%4=2 by omega))
    have cases : q%4=1 ∨ q%4=3 := by omega
    rcases cases with eq|eq <;> rw [eq] at hk <;> omega
  have five : 5∣k := by
    let t := k/2
    have split : k=2*t := by dsimp [t]; omega
    have mod3 : t%3=2 := by dsimp [t]; omega
    obtain ⟨r,hr,div,hr3⟩ := exists_prime_mod3 t mod3
    have rk : r∣k := split ▸ dvd_mul_of_dvd_right div 2
    have r2 : r≠2 := by
      intro eq
      have even : 2∣t := eq ▸ div
      dsimp [t] at even
      omega
    by_cases r5 : r=5
    · exact r5 ▸ rk
    · exact (noOther r hr hr3 r2 r5 rk).elim
  have no7 : ¬7∣k := by
    intro div
    have eq := unique 7 (by decide) (by decide) (by decide) p hp 13 h13 (lift 7 div) (by decide)
    have big := Nat.mul_le_mul_left q (show 4≤k by omega)
    rw [Nat.mul_comm q 4, ←shift] at big
    omega
  have no13 : ¬13∣k := fun div =>
    noFiveShift 13 (by decide) (by decide) (by decide) seed13 p hp (lift 13 div)
  exact ⟨by omega,no7,no13,noQ,noOther⟩

private theorem no_seed_of_odd_cycle {p b t m : ℕ} (odd : Odd m)
    (unity : (b:ZMod p)^m=1) (distinct : (-1:ZMod p)≠1) : ¬p∣b^t+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (b^t+1) p).mpr div
  push_cast at z
  have neg : (b:ZMod p)^t = -1 := by linear_combination z
  apply distinct
  calc
    _ = ((b:ZMod p)^t)^m := by rw [neg,odd.neg_one_pow]
    _ = ((b:ZMod p)^m)^t := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ = 1 := by rw [unity,one_pow]

private theorem no_seed_of_three_in_order {p b t m : ℕ} (noThree : ¬3∣t)
    (unity : (b:ZMod p)^(3*m)=1) (short : (b:ZMod p)^m≠1) : ¬p∣b^t+1 := by
  intro div
  have z := (ZMod.natCast_eq_zero_iff (b^t+1) p).mpr div
  push_cast at z
  have neg : (b:ZMod p)^t = -1 := by linear_combination z
  have square : (b:ZMod p)^(2*t)=1 := by rw [Nat.mul_comm,pow_mul,neg]; norm_num
  have order := orderOf_dvd_iff_pow_eq_one.mpr square
  have clean : ¬3∣orderOf (b:ZMod p) := fun h => by
    rcases Nat.prime_three.dvd_mul.mp (h.trans order) with bad|bad
    · exact (by decide : ¬3∣(2:ℕ)) bad
    · exact noThree bad
  have cop := (Nat.coprime_or_dvd_of_prime Nat.prime_three _).resolve_right clean
  apply short
  exact orderOf_dvd_iff_pow_eq_one.mp
    (cop.symm.dvd_of_dvd_mul_left (orderOf_dvd_iff_pow_eq_one.mpr unity))

private theorem no_seed109 {a e : ℕ} (a3 : ¬3∣a) : ¬(109∣2^a+1 ∨ 109∣1+5^e) := by
  rintro (div|div)
  · exact no_seed_of_three_in_order (b:=2) (m:=12) a3 (by decide +kernel) (by decide +kernel) div
  · exact no_seed_of_odd_cycle (p:=109) (b:=5) (m:=27) (by decide) (by decide +kernel)
      (by decide +kernel) (by simpa only [Nat.add_comm] using div)

private theorem no_seed2089 {a e : ℕ} (e3 : ¬3∣e) : ¬(2089∣2^a+1 ∨ 2089∣1+5^e) := by
  rintro (div|div)
  · exact no_seed_of_odd_cycle (b:=2) (m:=29) (by decide) (by decide +kernel) (by decide +kernel) div
  · exact no_seed_of_three_in_order (p:=2089) (b:=5) (m:=348) e3 (by decide +kernel) (by decide +kernel)
      (by simpa only [Nat.add_comm] using div)

private theorem cofactor_window {q p k width : ℕ} (pp : p.Prime) (shift : p+1=q*k)
    (mod60 : k%60=10) (no7 : ¬7∣k) (no13 : ¬13∣k)
    (checked : ∀ i : Fin width, ¬7∣10+60*i.val → ¬13∣10+60*i.val →
      ¬(q*(10+60*i.val)-1).Prime ∨ q*(10+60*i.val)-1=109 ∨
        q*(10+60*i.val)-1=2089 ∨ q*(10+60*i.val)-1=229)
    (not109 : p≠109) (not2089 : p≠2089) (not229 : p≠229) : 10+60*width≤k := by
  by_contra! small
  have fit : k/60<width := by omega
  have decomp : 10+60*(k/60)=k := by omega
  have front : q*k-1=p := by omega
  have test := checked ⟨k/60,fit⟩
  simp only at test
  rw [decomp,front] at test
  rcases test no7 no13 with composite|one|two|three
  · exact composite pp
  · exact not109 one
  · exact not2089 two
  · exact not229 three

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_terminal_seeded_supplier_lower_bounds {a e p q k : ℕ} {P : Finset ℕ}
    (prime : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ r ∈ P, (r+1)) = 2^(a+1)*5^e*(∏ r ∈ P, r))
    (terminal : e%4=2) (hq : q∈P) (hp : p∈P) (qmin : 5<q)
    (only : ∀ r ∈ P, 3 ∣ r+1 → r=q)
    (shift : p+1=q*k) (residue : k%6=4) (seedClass : p%12=1)
    (a3 : ¬3∣a) (e3 : ¬3∣e) (not229 : p≠229)
    (seed : p∣2^a+1 ∨ p∣1+5^e) :
    (q=11 → 2749≤p) ∧ (q=23 → 5749≤p) ∧ (q=29 → 10729≤p) ∧
      (q=47 → 8929≤p) ∧ (q=59 → 18289≤p) := by
  obtain ⟨mod60,no7,no13,_,_⟩ :=
    five_terminal_seeded_supplier_shape prime balance terminal hq hp qmin only shift residue seedClass
  have not109 : p≠109 := fun eq => no_seed109 a3 (eq ▸ seed)
  have not2089 : p≠2089 := fun eq => no_seed2089 e3 (eq ▸ seed)
  have window {w : ℕ} (cert : ∀ i : Fin w, ¬7∣10+60*i.val → ¬13∣10+60*i.val →
      ¬(q*(10+60*i.val)-1).Prime ∨ q*(10+60*i.val)-1=109 ∨
        q*(10+60*i.val)-1=2089 ∨ q*(10+60*i.val)-1=229) : 10+60*w≤k :=
    cofactor_window (prime p hp).1 shift mod60 no7 no13 cert not109 not2089 not229
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro rfl
    have bound := window (w:=4) (by decide +kernel)
    omega
  · rintro rfl
    have bound := window (w:=4) (by decide +kernel)
    omega
  · rintro rfl
    have bound := window (w:=6) (by decide +kernel)
    omega
  · rintro rfl
    have bound := window (w:=3) (by decide +kernel)
    omega
  · rintro rfl
    have bound := window (w:=5) (by decide +kernel)
    omega

end Erdos1052.ForcedCore
