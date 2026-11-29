import research.erdos1052.FiveOddDeepUnseededPrimes

/-! The first two remaining possibilities for a simple supplier of 2503. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 16000 in
theorem five_odd_deep_2503_supplier_candidates {a e p k : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P, q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1)) = 2^(a+1)*5^e*(∏ q∈P,q))
    (no2mod3 : ∀ q∈P,q%3≠2)
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P)
    (hp : p∈P) (large : 20023≤p) (shift : p+1=2503*k) (rem : k%6=2) :
    p=20023 ∨ p=125149 ∨ 260311≤p := by
  have exclude := five_odd_shift_exclusions prime balance no2mod3 core hp (by omega) shift
  have table : ∀ j : Fin 104, j.val%6=2 → ¬7∣j.val → ¬37∣j.val →
      j.val=8 ∨ j.val=50 ∨ ∃ d∈({5,7,11,13,17,59,67,113,227}:Finset ℕ),
        d<2503*j.val-1 ∧ d∣2503*j.val-1 := by decide +kernel
  by_cases small : k<104
  · rcases table ⟨k,small⟩ rem (exclude 7 (by decide)) (exclude 37 (by decide)) with
        eq|eq|⟨d,hd,less,div⟩
    · change k=8 at eq
      exact Or.inl (by omega)
    · change k=50 at eq
      exact Or.inr (Or.inl (by omega))
    · have nonunit : ∀ r∈({5,7,11,13,17,59,67,113,227}:Finset ℕ), 1<r := by decide
      have pform : 2503*k-1=p := by omega
      change d<2503*k-1 at less
      change d∣2503*k-1 at div
      rw [pform] at less div
      rcases (Nat.dvd_prime (prime p hp).1).mp div with one|all
      · have : 1<d := nonunit d hd
        omega
      · omega
  · exact Or.inr (Or.inr (by omega))

private theorem binary_pow_20023 : (2:ZMod 20023)^10011=1 := by
  have pow0 : (2:ZMod 20023)^0=1 := by simp
  have pow1 : (2:ZMod 20023)^1=2 := by
    calc
      (2:ZMod 20023)^1 = (2:ZMod 20023)^(0*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (1:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow0]
      _ = 2 := by decide
  have pow2 : (2:ZMod 20023)^2=4 := by
    calc
      (2:ZMod 20023)^2 = (2:ZMod 20023)^(1*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (2:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow1]
      _ = 4 := by decide
  have pow4 : (2:ZMod 20023)^4=16 := by
    calc
      (2:ZMod 20023)^4 = (2:ZMod 20023)^(2*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (4:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow2]
      _ = 16 := by decide
  have pow9 : (2:ZMod 20023)^9=512 := by
    calc
      (2:ZMod 20023)^9 = (2:ZMod 20023)^(4*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (16:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow4]
      _ = 512 := by decide
  have pow19 : (2:ZMod 20023)^19=3690 := by
    calc
      (2:ZMod 20023)^19 = (2:ZMod 20023)^(9*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (512:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow9]
      _ = 3690 := by decide
  have pow39 : (2:ZMod 20023)^39=920 := by
    calc
      (2:ZMod 20023)^39 = (2:ZMod 20023)^(19*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (3690:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow19]
      _ = 920 := by decide
  have pow78 : (2:ZMod 20023)^78=5434 := by
    calc
      (2:ZMod 20023)^78 = (2:ZMod 20023)^(39*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (920:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow39]
      _ = 5434 := by decide
  have pow156 : (2:ZMod 20023)^156=14454 := by
    calc
      (2:ZMod 20023)^156 = (2:ZMod 20023)^(78*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (5434:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow78]
      _ = 14454 := by decide
  have pow312 : (2:ZMod 20023)^312=18157 := by
    calc
      (2:ZMod 20023)^312 = (2:ZMod 20023)^(156*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (14454:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow156]
      _ = 18157 := by decide
  have pow625 : (2:ZMod 20023)^625=15931 := by
    calc
      (2:ZMod 20023)^625 = (2:ZMod 20023)^(312*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (18157:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow312]
      _ = 15931 := by decide
  have pow1251 : (2:ZMod 20023)^1251=10472 := by
    calc
      (2:ZMod 20023)^1251 = (2:ZMod 20023)^(625*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (15931:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow625]
      _ = 10472 := by decide
  have pow2502 : (2:ZMod 20023)^2502=16836 := by
    calc
      (2:ZMod 20023)^2502 = (2:ZMod 20023)^(1251*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (10472:ZMod 20023)^2*(2:ZMod 20023)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow1251]
      _ = 16836 := by decide
  have pow5005 : (2:ZMod 20023)^5005=10616 := by
    calc
      (2:ZMod 20023)^5005 = (2:ZMod 20023)^(2502*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (16836:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow2502]
      _ = 10616 := by decide
  have pow10011 : (2:ZMod 20023)^10011=1 := by
    calc
      (2:ZMod 20023)^10011 = (2:ZMod 20023)^(5005*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 20023)^k) (by decide)
      _ = (10616:ZMod 20023)^2*(2:ZMod 20023)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow5005]
      _ = 1 := by decide
  exact pow10011

private theorem binary_pow_125149 : (2:ZMod 125149)^62574=-1 := by
  have pow0 : (2:ZMod 125149)^0=1 := by simp
  have pow1 : (2:ZMod 125149)^1=2 := by
    calc
      (2:ZMod 125149)^1 = (2:ZMod 125149)^(0*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (1:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow0]
      _ = 2 := by decide
  have pow3 : (2:ZMod 125149)^3=8 := by
    calc
      (2:ZMod 125149)^3 = (2:ZMod 125149)^(1*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (2:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow1]
        simp only [pow_one]
      _ = 8 := by decide
  have pow7 : (2:ZMod 125149)^7=128 := by
    calc
      (2:ZMod 125149)^7 = (2:ZMod 125149)^(3*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (8:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow3]
      _ = 128 := by decide
  have pow15 : (2:ZMod 125149)^15=32768 := by
    calc
      (2:ZMod 125149)^15 = (2:ZMod 125149)^(7*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (128:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow7]
      _ = 32768 := by decide
  have pow30 : (2:ZMod 125149)^30=88553 := by
    calc
      (2:ZMod 125149)^30 = (2:ZMod 125149)^(15*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (32768:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow15]
      _ = 88553 := by decide
  have pow61 : (2:ZMod 125149)^61=95534 := by
    calc
      (2:ZMod 125149)^61 = (2:ZMod 125149)^(30*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (88553:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow30]
      _ = 95534 := by decide
  have pow122 : (2:ZMod 125149)^122=4033 := by
    calc
      (2:ZMod 125149)^122 = (2:ZMod 125149)^(61*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (95534:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow61]
      _ = 4033 := by decide
  have pow244 : (2:ZMod 125149)^244=120868 := by
    calc
      (2:ZMod 125149)^244 = (2:ZMod 125149)^(122*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (4033:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow122]
      _ = 120868 := by decide
  have pow488 : (2:ZMod 125149)^488=55207 := by
    calc
      (2:ZMod 125149)^488 = (2:ZMod 125149)^(244*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (120868:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow244]
      _ = 55207 := by decide
  have pow977 : (2:ZMod 125149)^977=118504 := by
    calc
      (2:ZMod 125149)^977 = (2:ZMod 125149)^(488*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (55207:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow488]
      _ = 118504 := by decide
  have pow1955 : (2:ZMod 125149)^1955=82005 := by
    calc
      (2:ZMod 125149)^1955 = (2:ZMod 125149)^(977*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (118504:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow977]
      _ = 82005 := by decide
  have pow3910 : (2:ZMod 125149)^3910=63659 := by
    calc
      (2:ZMod 125149)^3910 = (2:ZMod 125149)^(1955*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (82005:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow1955]
      _ = 63659 := by decide
  have pow7821 : (2:ZMod 125149)^7821=37024 := by
    calc
      (2:ZMod 125149)^7821 = (2:ZMod 125149)^(3910*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (63659:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow3910]
      _ = 37024 := by decide
  have pow15643 : (2:ZMod 125149)^15643=39158 := by
    calc
      (2:ZMod 125149)^15643 = (2:ZMod 125149)^(7821*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (37024:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow7821]
      _ = 39158 := by decide
  have pow31287 : (2:ZMod 125149)^31287=46832 := by
    calc
      (2:ZMod 125149)^31287 = (2:ZMod 125149)^(15643*2+1) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (39158:ZMod 125149)^2*(2:ZMod 125149)^1 := by
        conv_lhs => rw [pow_add,pow_mul,pow15643]
      _ = 46832 := by decide
  have pow62574 : (2:ZMod 125149)^62574=125148 := by
    calc
      (2:ZMod 125149)^62574 = (2:ZMod 125149)^(31287*2+0) :=
        congrArg (fun k : ℕ => (2:ZMod 125149)^k) (by decide)
      _ = (46832:ZMod 125149)^2*(2:ZMod 125149)^0 := by
        conv_lhs => rw [pow_add,pow_mul,pow31287]
      _ = 125148 := by decide
  simpa only [show (125148:ZMod 125149)=-1 by decide] using pow62574

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_deep_small_2503_suppliers_unseeded {a e p : ℕ}
    (odd : Odd a) (deep : 2^9∣e) (choice : p=20023 ∨ p=125149) :
    ¬p∣2^a+1 ∧ ¬p∣1+5^e := by
  have facts : p.Prime ∧ p≠2 ∧ ¬1024∣p-1 := by
    rcases choice with rfl|rfl
    · exact ⟨by norm_num,by decide,by decide⟩
    · exact ⟨by norm_num,by decide,by decide⟩
  obtain ⟨pr,ne2,bad⟩ := facts
  refine ⟨?_,fun d => bad (five_power_order_divisor (b:=5) (v:=9) pr ne2
    (by simpa only [Nat.add_comm 1 (5^e)] using d) deep)⟩
  rcases choice with rfl|rfl
  · exact odd_binary_blocked_by_period (m:=10011) binary_pow_20023 (by decide) (by decide)
  · exact odd_binary_blocked_by_negative_even_power (m:=62574) binary_pow_125149
      (by decide) odd (by decide)

end Erdos1052.ForcedCore
