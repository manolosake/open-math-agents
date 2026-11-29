import research.erdos1052.FiveOddFour5839Next
import research.erdos1052.FiveTerminalSeededSupplier
import research.erdos1052.FiveDenseSmallSupport

/-! Simple suppliers of 9739 and later required primes in its branch. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_square_append_digit)

private theorem power_9739_2 : (2:ZMod 9739)^1082=2768 := by
  have h0 : (2:ZMod 9739)^1=2 := by simp
  have h1 : (2:ZMod 9739)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 9739)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 9739)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 9739)^16=7102 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 9739)^33=246 :=
    dense_square_append_digit (n:=16) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 9739)^67=4164 :=
    dense_square_append_digit (n:=33) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 9739)^135=6952 :=
    dense_square_append_digit (n:=67) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 9739)^270=5386 :=
    dense_square_append_digit (n:=135) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 9739)^541=2769 :=
    dense_square_append_digit (n:=270) (bit:=1) h8 (by decide +kernel)
  exact dense_square_append_digit (n:=541) (bit:=0) h9 (by decide +kernel)

private theorem power_19477_2 : (2:ZMod 19477)^3246=19476 := by
  have h0 : (2:ZMod 19477)^1=2 := by simp
  have h1 : (2:ZMod 19477)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 19477)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 19477)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 19477)^25=15038 :=
    dense_square_append_digit (n:=12) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 19477)^50=13474 :=
    dense_square_append_digit (n:=25) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 19477)^101=7118 :=
    dense_square_append_digit (n:=50) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 19477)^202=6247 :=
    dense_square_append_digit (n:=101) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 19477)^405=5679 :=
    dense_square_append_digit (n:=202) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 19477)^811=13735 :=
    dense_square_append_digit (n:=405) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 19477)^1623=11483 :=
    dense_square_append_digit (n:=811) (bit:=1) h9 (by decide +kernel)
  exact dense_square_append_digit (n:=1623) (bit:=0) h10 (by decide +kernel)

private theorem power_38953_2 : (2:ZMod 38953)^3246=38952 := by
  have h0 : (2:ZMod 38953)^1=2 := by simp
  have h1 : (2:ZMod 38953)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 38953)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 38953)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 38953)^25=15899 :=
    dense_square_append_digit (n:=12) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 38953)^50=12184 :=
    dense_square_append_digit (n:=25) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 38953)^101=38899 :=
    dense_square_append_digit (n:=50) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 38953)^202=2916 :=
    dense_square_append_digit (n:=101) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 38953)^405=22604 :=
    dense_square_append_digit (n:=202) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 38953)^811=27583 :=
    dense_square_append_digit (n:=405) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 38953)^1623=22739 :=
    dense_square_append_digit (n:=811) (bit:=1) h9 (by decide +kernel)
  exact dense_square_append_digit (n:=1623) (bit:=0) h10 (by decide +kernel)

private theorem power_38953_5 : (5:ZMod 38953)^12984=34491 := by
  have h0 : (5:ZMod 38953)^1=5 := by simp
  have h1 : (5:ZMod 38953)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 38953)^6=15625 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 38953)^12=22174 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 38953)^25=29644 :=
    dense_square_append_digit (n:=12) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 38953)^50=26009 :=
    dense_square_append_digit (n:=25) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 38953)^101=12462 :=
    dense_square_append_digit (n:=50) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 38953)^202=34786 :=
    dense_square_append_digit (n:=101) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 38953)^405=32161 :=
    dense_square_append_digit (n:=202) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 38953)^811=15607 :=
    dense_square_append_digit (n:=405) (bit:=1) h8 (by decide +kernel)
  have h10 : (5:ZMod 38953)^1623=26700 :=
    dense_square_append_digit (n:=811) (bit:=1) h9 (by decide +kernel)
  have h11 : (5:ZMod 38953)^3246=11147 :=
    dense_square_append_digit (n:=1623) (bit:=0) h10 (by decide +kernel)
  have h12 : (5:ZMod 38953)^6492=34492 :=
    dense_square_append_digit (n:=3246) (bit:=0) h11 (by decide +kernel)
  exact dense_square_append_digit (n:=6492) (bit:=0) h12 (by decide +kernel)

private theorem supplier_with_cofactor_cases {a e q cutoff first : ℕ} {P C : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (mem : q∈P)
    (qmin : 313<q) (q6 : q%6=1) (nb : ¬q∣2^a+1) (nf : ¬q∣1+5^e)
    (table : ∀ j : Fin cutoff, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=first ∨ ∃ d∈C, 1<d ∧ d<q*j.val-1 ∧ d∣q*j.val-1) :
    ∃ r∈P, q∣r+1 ∧ (r=q*first-1 ∨ q*cutoff-1≤r) := by
  obtain ⟨r,hr,greater,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp ((show 3<313 by decide).trans (qmin.trans greater)) (no2mod3 r hr) q6 shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (qmin.trans greater) shift
  have eqr : q*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  have pform : (q*k-1).Prime := eqr.symm ▸ rp
  rcases certified_cofactor pform k6 blocked table with hit|large
  · exact Or.inl (eqr.symm.trans (by rw [hit]))
  · rw [←eqr]
    exact Or.inr (Nat.sub_le_sub_right (Nat.mul_le_mul_left q large) 1)

set_option maxRecDepth 16000 in
theorem five_odd_four_9739_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (a3 : ¬3∣a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (mem : 9739∈P) :
    ∃ r∈P, 9739∣r+1 ∧ (r=19477 ∨ 486949≤r) := by
  have nb : ¬9739∣2^a+1 := by
    apply no_seed_of_three_in_order (b:=2) (m:=1082) a3
    · change (2:ZMod 9739)^(3*1082)=1
      rw [pow_mul',power_9739_2]
      decide +kernel
    · change (2:ZMod 9739)^1082≠1
      rw [power_9739_2]
      decide +kernel
  have nf : ¬9739∣1+5^e := by
    intro h
    exact (by decide : ¬8∣9739-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 50, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({5,7,13,17,19}:Finset ℕ), 1<d ∧ d<9739*j.val-1 ∧ d∣9739*j.val-1 := by
    decide +kernel
  simpa only [show 9739*2-1=19477 by decide, show 9739*50-1=486949 by decide] using
    supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_19477_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (mem : 19477∈P) :
    ∃ r∈P, 19477∣r+1 ∧ (r=38953 ∨ 389539≤r) := by
  have nb : ¬19477∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=3246) (power_19477_2.trans (by decide))
      (by decide) odd (by decide)
  have nf : ¬19477∣1+5^e := by
    intro h
    exact (by decide : ¬8∣19477-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 20, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({5}:Finset ℕ), 1<d ∧ d<19477*j.val-1 ∧ d∣19477*j.val-1 := by
    decide +kernel
  simpa only [show 19477*2-1=38953 by decide, show 19477*20-1=389539 by decide] using
    supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_38953_needs_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (e3 : ¬3∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (mem : 38953∈P) :
    ∃ r∈P, 38953∣r+1 ∧ 8491753≤r := by
  have nb : ¬38953∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=3246) (power_38953_2.trans (by decide))
      (by decide) odd (by decide)
  have nf : ¬38953∣1+5^e := by
    intro h
    apply no_seed_of_three_in_order (b:=5) (m:=12984) e3 _ _
      (by simpa only [Nat.add_comm 1 (5^e)] using h)
    · change (5:ZMod 38953)^(3*12984)=1
      rw [pow_mul',power_38953_5]
      decide +kernel
    · change (5:ZMod 38953)^12984≠1
      rw [power_38953_5]
      decide +kernel
  have table : ∀ j : Fin 218, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5,7,11,13,17,19,449,827}:Finset ℕ), 1<d ∧ d<38953*j.val-1 ∧ d∣38953*j.val-1 := by
    decide +kernel
  obtain ⟨r,hr,div,hit|large⟩ := supplier_with_cofactor_cases prime balance no2mod3 core mem
    (by decide) (by decide) nb nf table
  · exact (((prime r hr).1.ne_zero) (by simpa using hit)).elim
  · exact ⟨r,hr,div,large⟩

private theorem power_389539_2 : (2:ZMod 389539)^129846=54148 := by
  have h0 : (2:ZMod 389539)^1=2 := by simp
  have h1 : (2:ZMod 389539)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 389539)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 389539)^15=32768 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 389539)^31=344680 :=
    dense_square_append_digit (n:=15) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 389539)^63=332353 :=
    dense_square_append_digit (n:=31) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 389539)^126=58691 :=
    dense_square_append_digit (n:=63) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 389539)^253=269747 :=
    dense_square_append_digit (n:=126) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 389539)^507=181625 :=
    dense_square_append_digit (n:=253) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 389539)^1014=309488 :=
    dense_square_append_digit (n:=507) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 389539)^2028=246051 :=
    dense_square_append_digit (n:=1014) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 389539)^4057=223676 :=
    dense_square_append_digit (n:=2028) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 389539)^8115=243944 :=
    dense_square_append_digit (n:=4057) (bit:=1) h11 (by decide +kernel)
  have h13 : (2:ZMod 389539)^16230=360262 :=
    dense_square_append_digit (n:=8115) (bit:=0) h12 (by decide +kernel)
  have h14 : (2:ZMod 389539)^32461=313858 :=
    dense_square_append_digit (n:=16230) (bit:=1) h13 (by decide +kernel)
  have h15 : (2:ZMod 389539)^64923=54149 :=
    dense_square_append_digit (n:=32461) (bit:=1) h14 (by decide +kernel)
  exact dense_square_append_digit (n:=64923) (bit:=0) h15 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_389539_needs_large_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (a3 : ¬3∣a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (p9739 : 9739∈P) (mem : 389539∈P) :
    ∃ r∈P, 389539∣r+1 ∧ 49860991≤r := by
  have nb : ¬389539∣2^a+1 := by
    apply no_seed_of_three_in_order (b:=2) (m:=129846) a3
    · change (2:ZMod 389539)^(3*129846)=1
      rw [pow_mul',power_389539_2]
      decide +kernel
    · change (2:ZMod 389539)^129846≠1
      rw [power_389539_2]
      decide +kernel
  have nf : ¬389539∣1+5^e := by
    intro h
    exact (by decide : ¬8∣389539-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 128, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=122 ∨ ∃ d∈({11,13,19,131,211}:Finset ℕ),
        1<d ∧ d<389539*j.val-1 ∧ d∣389539*j.val-1 := by decide +kernel
  obtain ⟨r,hr,div,hit|large⟩ := supplier_with_cofactor_cases prime balance no2mod3 core mem
    (by decide) (by decide) nb nf table
  · obtain ⟨close,_,unique,_,_,_,_,_⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) balance
    have p487 := close 487 (by norm_num) (by decide) (by decide) 9739 p9739 (by decide)
    have d61 : 61∣r+1 := by rw [hit]; decide
    have eq := unique 61 (by decide) (by decide) (by decide) r hr 487 p487 d61 (by decide)
    omega
  · exact ⟨r,hr,div,large⟩

private theorem no_binary_seed_of_square_root {p a m : ℕ} (pp : p.Prime) (x : ZMod p)
    (sq : x^2=2) (nz : x≠0) (exp : 2*m=p-1) (odd : Odd m) (distinct : (-1:ZMod p)≠1) :
    ¬p∣2^a+1 := by
  apply odd_binary_blocked_by_period (m:=m) _ odd distinct
  rw [←sq,←pow_mul,exp]
  exact @ZMod.pow_card_sub_one_eq_one p ⟨pp⟩ x nz

private theorem binary_power_16381 (pr : Nat.Prime 16381) : (2:ZMod 16381)^8190 = -1 := by
  let pf : Fact (Nat.Prime 16381) := ⟨pr⟩
  calc
    _ = ((@legendreSym 16381 pf 2 : ℤ) : ZMod 16381) :=
      (@legendreSym.eq_pow 16381 pf (2:ℤ)).symm
    _ = -1 := by
      rw [@legendreSym.at_two 16381 pf (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      change ((-1:ℤ) : ZMod 16381) = -1
      norm_num

set_option maxRecDepth 16000 in
theorem five_odd_four_12799_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 12799∈P) : ∃ r∈P, 12799∣r+1 ∧ (r=639949 ∨ 2790181≤r) := by
  have nb : ¬12799∣2^a+1 :=
    no_binary_seed_of_square_root (m:=6399) (prime _ mem).1 160 (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  have nf : ¬12799∣1+5^e := by
    intro h
    exact (by decide : ¬8∣12799-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 218, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=50 ∨ ∃ d∈({11,13,17,19,29,43,503,1361}:Finset ℕ), 1<d ∧ d<12799*j.val-1 ∧ d∣12799*j.val-1 := by
    decide +kernel
  simpa only [show 12799*50-1=639949 by decide, show 12799*218-1=2790181 by decide] using
    supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_12703_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 12703∈P) : ∃ r∈P, 12703∣r+1 ∧ (r=635149 ∨ 3531433≤r) := by
  have nb : ¬12703∣2^a+1 :=
    no_binary_seed_of_square_root (m:=6351) (prime _ mem).1 2348 (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  have nf : ¬12703∣1+5^e := by
    intro h
    exact (by decide : ¬8∣12703-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 278, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=50 ∨ ∃ d∈({5,7,13,17,29,97,151,191}:Finset ℕ), 1<d ∧ d<12703*j.val-1 ∧ d∣12703*j.val-1 := by
    decide +kernel
  simpa only [show 12703*50-1=635149 by decide, show 12703*278-1=3531433 by decide] using
    supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_16381_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 16381∈P) : ∃ r∈P, 16381∣r+1 ∧ (r=327619 ∨ 3276199≤r) := by
  have nb : ¬16381∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=8190) (binary_power_16381 (prime _ mem).1)
      (by decide) odd (by decide)
  have nf : ¬16381∣1+5^e := by
    intro h
    exact (by decide : ¬8∣16381-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 200, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=20 ∨ ∃ d∈({5,7,17,19,37,181,233}:Finset ℕ), 1<d ∧ d<16381*j.val-1 ∧ d∣16381*j.val-1 := by
    decide +kernel
  simpa only [show 16381*20-1=327619 by decide, show 16381*200-1=3276199 by decide] using
    supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

set_option maxRecDepth 16000 in
theorem five_odd_four_20479_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : 4∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 20479∈P) : ∃ r∈P, 20479∣r+1 ∧ (r=409579 ∨ 1023949≤r) := by
  have nb : ¬20479∣2^a+1 :=
    no_binary_seed_of_square_root (m:=10239) (prime _ mem).1 1675 (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
  have nf : ¬20479∣1+5^e := by
    intro h
    exact (by decide : ¬8∣20479-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  have table : ∀ j : Fin 50, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=20 ∨ ∃ d∈({7,67,173}:Finset ℕ), 1<d ∧ d<20479*j.val-1 ∧ d∣20479*j.val-1 := by
    decide +kernel
  simpa only [show 20479*20-1=409579 by decide, show 20479*50-1=1023949 by decide] using
    supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

private theorem power_31249_2 : (2:ZMod 31249)^434=31248 := by
  have h0 : (2:ZMod 31249)^1=2 := by simp
  have h1 : (2:ZMod 31249)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 31249)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 31249)^13=8192 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 31249)^27=3273 :=
    dense_square_append_digit (n:=13) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 31249)^54=25371 :=
    dense_square_append_digit (n:=27) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 31249)^108=20739 :=
    dense_square_append_digit (n:=54) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 31249)^217=21019 :=
    dense_square_append_digit (n:=108) (bit:=1) h6 (by decide +kernel)
  exact dense_square_append_digit (n:=217) (bit:=0) h7 (by decide +kernel)

private theorem power_31249_5 : (5:ZMod 31249)^248=8216 := by
  have h0 : (5:ZMod 31249)^1=5 := by simp
  have h1 : (5:ZMod 31249)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 31249)^7=15627 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 31249)^15=23468 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 31249)^31=10742 :=
    dense_square_append_digit (n:=15) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 31249)^62=19256 :=
    dense_square_append_digit (n:=31) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 31249)^124=24151 :=
    dense_square_append_digit (n:=62) (bit:=0) h5 (by decide +kernel)
  exact dense_square_append_digit (n:=124) (bit:=0) h6 (by decide +kernel)

set_option maxRecDepth 16000 in
theorem five_odd_four_31249_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (e7 : ¬7∣e) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (mem : 31249∈P) : ∃ r∈P, 31249∣r+1 ∧ (r=62497 ∨ 2499919≤r) := by
  have nb : ¬31249∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=434) (power_31249_2.trans (by decide))
      (by decide) odd (by decide)
  have nf : ¬31249∣1+5^e := by
    intro div
    have z := (ZMod.natCast_eq_zero_iff (1+5^e) 31249).mpr div
    push_cast at z
    have neg : (5:ZMod 31249)^e=-1 := by linear_combination z
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    have cycle : ((5:ZMod 31249)^248)^7=1 := by
      rw [power_31249_5]
      decide +kernel
    have nontrivial : (5:ZMod 31249)^248≠1 := by
      rw [power_31249_5]
      decide +kernel
    have ord : orderOf ((5:ZMod 31249)^248)=7 := by
      simpa using (orderOf_eq_prime_pow (p:=7) (n:=0) (x:=((5:ZMod 31249)^248))
        (by simpa using nontrivial) (by simpa using cycle))
    have unity : ((5:ZMod 31249)^248)^e=1 := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,neg,(show Even 248 by decide).neg_one_pow]
    have dvd := orderOf_dvd_of_pow_eq_one unity
    exact e7 (ord ▸ dvd)
  have table : ∀ j : Fin 80, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({7,23,31}:Finset ℕ), 1<d ∧ d<31249*j.val-1 ∧ d∣31249*j.val-1 := by
    decide +kernel
  simpa only [show 31249*2-1=62497 by decide, show 31249*80-1=2499919 by decide] using
    supplier_with_cofactor_cases prime balance no2mod3 core mem (by decide) (by decide) nb nf table

end Erdos1052.ForcedCore
