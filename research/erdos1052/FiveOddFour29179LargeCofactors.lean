import research.erdos1052.FiveOddFourDeepChainAt29179RootCharge

/-! The classified low support restricts cofactors of ordinary suppliers below 511696. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private abbrev occupiedWithout131071 := oddFour29179OccupiedSlots ++
  [(997,199399), (2539,126949), (2557,127849), (102397,204793), (31981,255847)]

private def cofactorPrimesWithout131071 : Finset ℕ :=
  {4999,5119,8191,12703,12799,19477,20479,29179,41149,49957,49999,62497,79999,81919,
   126949,127849,163819,199399,199999,204793,255847}

def oddFour29179AvailableLargeCofactorPrimes (has163819 : Bool) : Finset ℕ :=
  cofactorPrimesWithout131071.erase (if has163819 then 8191 else 163819)

set_option maxRecDepth 16000 in
private theorem occupied_data_without131071 : ∀ s∈occupiedWithout131071,
    s.2∈oddFour29179LowSupportWithout131071 ∧ s.1∣s.2+1 ∧
      ∀ ell∈(s.2+1).primeFactors, ell=2 ∨ ell=5 ∨ ell=s.1 := by decide +kernel

set_option maxRecDepth 16000 in
private theorem classified_low_shift_factor_is_free_or_occupied :
    ∀ p∈oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ),
      p≠3 → p≠313 → p∈cofactorPrimesWithout131071 ∨ p∈occupiedWithout131071.map Prod.fst :=
  by decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_available_low_shift_factor {a e r d : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (mem : r∈P) (large : 255848≤r) (small : d<255848)
    (dp : d.Prime) (d2 : d≠2) (d5 : d≠5) (divides : d∣r+1) :
    d∈oddFour29179AvailableLargeCofactorPrimes (decide (163819∈P)) := by
  obtain ⟨close, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have ordinary : d∉({5}:Finset ℕ) := by simpa using d5
  have dmem := close d dp d2 ordinary r mem divides
  have known : d∈P.filter (fun p => p<255848) := Finset.mem_filter.mpr ⟨dmem, small⟩
  rw [classified] at known
  have known' : d∈oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ) :=
    Finset.union_subset_union_right (Finset.filter_subset ..) known
  have notThree : d≠3 := by
    rintro rfl
    exact no2mod3 r mem (by omega)
  have not313 : d≠313 := by
    rintro rfl
    exact no313 r mem divides
  have occupied {s : ℕ} (sm : s∈P) (sd : d∣s+1) (low : s<255848) : False := by
    have same := unique d dp d2 ordinary r mem s sm divides sd
    omega
  rcases classified_low_shift_factor_is_free_or_occupied d known' notThree not313 with free | slot
  · refine Finset.mem_erase.mpr ⟨?_, free⟩
    by_cases has : 163819∈P
    · simp only [decide_eq_true has, if_true]
      rintro rfl
      exact occupied has (by decide) (by decide)
    · simpa [has] using (show d≠163819 from fun h => has (h ▸ dmem))
  obtain ⟨⟨other, s⟩, slot, same⟩ := List.mem_map.mp slot
  dsimp at same
  subst other
  obtain ⟨fixed, sd, _⟩ := occupied_data_without131071 (d,s) slot
  obtain ⟨sm, low⟩ := Finset.mem_filter.mp (classified.symm ▸ Finset.mem_union_left _ fixed)
  exact (occupied sm sd low).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem five_odd_four_29179_large_cofactor_prime_divisors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (mem : r∈P) (qp : q.Prime) (qmin : 997≤q)
    (shift : r+1=q*k) (res : k%6=2) (small : k<511696) :
    ∀ d∈k.primeFactors, d=2 ∨ d=5 ∨
      d∈oddFour29179AvailableLargeCofactorPrimes (decide (163819∈P)) ∧ d≠q := by
  intro d factor
  by_cases d2 : d=2
  · exact Or.inl d2
  by_cases d5 : d=5
  · exact Or.inr (Or.inl d5)
  obtain ⟨dp, dk, _⟩ := Nat.mem_primeFactors.mp factor
  have even : 2∣k := ⟨k/2, by omega⟩
  have dn2 : ¬d∣2 := fun div => d2 ((Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp div)
  have twice := Nat.le_of_dvd (show 0<k by omega)
    ((dp.coprime_iff_not_dvd.mpr dn2).mul_dvd_of_dvd_of_dvd dk even)
  have divides : d∣r+1 := by rw [shift]; exact dk.mul_left q
  have d3 : d≠3 := by
    rintro rfl
    exact no2mod3 r mem (by omega)
  have d313 : d≠313 := by
    rintro rfl
    exact no313 r mem divides
  obtain ⟨close, _, unique, _, _, square, _, _⟩ := facts prime (hK5 e) balance
  have ordinary : d∉({5}:Finset ℕ) := by simpa using d5
  have dmem := close d dp d2 ordinary r mem divides
  have notQ : d≠q := by
    rintro rfl
    apply square d dp d2 ordinary r mem
    rw [shift]
    exact mul_dvd_mul (dvd_refl d) dk
  have known : d∈oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ) := by
    have low : d∈P.filter (fun p => p<255848) := Finset.mem_filter.mpr ⟨dmem, by omega⟩
    rw [classified] at low
    rcases Finset.mem_union.mp low with fixed | optional
    · exact Finset.mem_union_left _ fixed
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp optional).1
  have collision {s : ℕ} (sm : s∈P) (sd : d∣s+1)
      (factors : ∀ ell∈(s+1).primeFactors, ell=2 ∨ ell=5 ∨ ell=d) : False := by
    have equal := unique d dp d2 ordinary r mem s sm divides sd
    have qs : q∣s+1 := equal ▸ (show q∣r+1 from ⟨k,shift⟩)
    rcases factors q (Nat.mem_primeFactors.mpr ⟨qp, qs, by omega⟩) with h | h | h
    · omega
    · omega
    · exact notQ h.symm
  rcases classified_low_shift_factor_is_free_or_occupied d known d3 d313 with free | occupied
  · have notErased : d ≠ (if decide (163819∈P) then 8191 else 163819) := by
      by_cases has : 163819∈P
      · simp only [if_pos (decide_eq_true has)]
        rintro rfl
        exact collision has (by decide) (by decide +kernel)
      · simpa [has] using (show d≠163819 from fun h => has (h ▸ dmem))
    exact Or.inr (Or.inr ⟨Finset.mem_erase.mpr ⟨notErased, free⟩, notQ⟩)
  obtain ⟨⟨other, s⟩, slot, equal⟩ := List.mem_map.mp occupied
  dsimp at equal
  subst other
  obtain ⟨fixed, sd, factors⟩ := occupied_data_without131071 (d,s) slot
  have sm : s∈P := (Finset.mem_filter.mp (classified.symm ▸ Finset.mem_union_left _ fixed)).1
  exact (collision sm sd factors).elim

private def commonLargeCofactors29179 : Finset ℕ :=
  {2, 8, 20, 32, 50, 80, 128, 200, 320, 500, 512, 800, 1250, 1280, 2000, 2048, 3200, 5000, 5120,
   8000, 8192, 9998, 10238, 12500, 12800, 20000, 20480, 25406, 25598, 31250, 32000, 32768,
   38954, 39992, 40952, 40958, 50000, 51200, 58358, 80000, 81920, 82298, 99914, 99980, 99998,
   101624, 102380, 102392, 124994, 125000, 128000, 131072, 155816, 159968, 159998, 163808,
   163832, 163838, 200000, 204800, 233432, 249950, 253898, 254060, 255698, 255950, 255980,
   312500, 320000, 327680, 329192, 389540, 398798, 399656, 399920, 399992, 399998, 406496,
   409520, 409568, 409580, 409586, 499976, 500000, 511694}

def oddFour29179LargeCofactors (has163819 : Bool) : Finset ℕ :=
  commonLargeCofactors29179 ∪ (if has163819 then {327638} else {16382, 65528, 163820, 262112, 409550})

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem verified_pure_large_cofactors (has : Bool) :
    ∀ i : Fin 20, ∀ j : Fin 10,
      let value := 2^i.val*5^j.val
      value < 511696 → value%6=2 → value∈oddFour29179LargeCofactors has := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem verified_ordinary_large_cofactors (has : Bool) :
    ∀ i : Fin 7, ∀ j : Fin 3, ∀ d ∈ oddFour29179AvailableLargeCofactorPrimes has,
      let value := 2^i.val*5^j.val*d
      value < 511696 → value%6=2 → value∈oddFour29179LargeCofactors has := by
  cases has <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_large_cofactors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (mem : r∈P) (qp : q.Prime) (qmin : 997≤q)
    (shift : r+1=q*k) (res : k%6=2) (small : k<511696) :
    k∈oddFour29179LargeCofactors (decide (163819∈P)) := by
  let some163819 := decide (163819∈P)
  let free := oddFour29179AvailableLargeCofactorPrimes some163819
  let evenFree := ordCompl[2] k
  let rest := ordCompl[5] evenFree
  have floor : ∀ p∈free, 4999≤p := by
    intro p h
    have member := (Finset.mem_erase.mp h).2
    exact (by decide +kernel : ∀ d∈cofactorPrimesWithout131071, 4999≤d) p member
  have residual : rest∈insert 1 free := by
    apply cofactor_ordCompl_mem (minimum:=4999) (by omega)
      (small.trans_le (by decide : 511696≤4999^2)) floor
    intro d hd
    rcases five_odd_four_29179_large_cofactor_prime_divisors prime balance no2mod3 no313
        classified mem qp qmin shift res small d hd with h | h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have iBound : k.factorization 2<20 :=
    (Nat.factorization_le_of_le_pow (show k≤(2:ℕ)^19 by omega)).trans_lt (by decide)
  have jBound : evenFree.factorization 5<10 :=
    (Nat.factorization_le_of_le_pow (show evenFree≤(5:ℕ)^9 from
      (Nat.ordCompl_le k 2).trans (by omega))).trans_lt (by decide)
  have formula : 2^(k.factorization 2)*5^(evenFree.factorization 5)*rest=k := by
    rw [mul_assoc, show 5^(evenFree.factorization 5)*rest=evenFree from
      Nat.ordProj_mul_ordCompl_eq_self evenFree 5]
    exact Nat.ordProj_mul_ordCompl_eq_self k 2
  rcases Finset.mem_insert.mp residual with one | ordinary
  · have value : 2^(k.factorization 2)*5^(evenFree.factorization 5)=k := by
      simpa only [one, mul_one] using formula
    have checked := verified_pure_large_cofactors some163819 ⟨_, iBound⟩ ⟨_, jBound⟩
    change 2^(k.factorization 2)*5^(evenFree.factorization 5)<511696 →
      (2^(k.factorization 2)*5^(evenFree.factorization 5))%6=2 →
      2^(k.factorization 2)*5^(evenFree.factorization 5)∈oddFour29179LargeCofactors some163819 at checked
    rw [value] at checked
    exact checked small res
  · have narrow : 2^(k.factorization 2)*5^(evenFree.factorization 5)<103 := by
      have lower := Nat.mul_le_mul_left
        (2^(k.factorization 2)*5^(evenFree.factorization 5)) (floor _ ordinary)
      rw [formula] at lower
      omega
    have twoLe : 2^(k.factorization 2) ≤ 2^(k.factorization 2)*5^(evenFree.factorization 5) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have fiveLe : 5^(evenFree.factorization 5) ≤ 2^(k.factorization 2)*5^(evenFree.factorization 5) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have iSmall : k.factorization 2<7 := by
      by_contra! large
      have lower := Nat.pow_le_pow_right (by decide : 0<2) large
      omega
    have jSmall : evenFree.factorization 5<3 := by
      by_contra! large
      have lower := Nat.pow_le_pow_right (by decide : 0<5) large
      omega
    have checked := verified_ordinary_large_cofactors some163819 ⟨_, iSmall⟩ ⟨_, jSmall⟩ rest ordinary
    change 2^(k.factorization 2)*5^(evenFree.factorization 5)*rest<511696 →
      (2^(k.factorization 2)*5^(evenFree.factorization 5)*rest)%6=2 →
      2^(k.factorization 2)*5^(evenFree.factorization 5)*rest∈oddFour29179LargeCofactors some163819 at checked
    rw [formula] at checked
    exact checked small res

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem oddFour29179LargeCofactors_card :
    (oddFour29179LargeCofactors false).card = 90 ∧
      (oddFour29179LargeCofactors true).card = 86 := by decide +kernel

private theorem supplier_cases_from_29179_large_cofactors {a e r q threshold : ℕ}
    {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (has163819 : 163819∈P) (mem : r∈P)
    (qp : q.Prime) (qmin : 997≤q) (qres : q%6=1) (divides : q∣r+1) (cut : threshold≤511696)
    (table : ∀ k∈oddFour29179LargeCofactors true, k<threshold → (¬q∣k) →
      k∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives.image (fun k => q*k-1) ∨ q*threshold-1≤r := by
  have lower := Nat.le_of_dvd (show 0<r+1 by omega) divides
  obtain ⟨k, shift⟩ := divides
  have rem := cofactor_mod_six (prime r mem).1 (by omega) (no2mod3 r mem) qres shift
  have formula : q*k-1=r := by rw [←shift, Nat.add_sub_cancel]
  by_cases small : k<threshold
  · have entry := five_odd_four_29179_large_cofactors prime balance no2mod3 no313 classified
      mem qp qmin shift rem (small.trans_le cut)
    rw [decide_eq_true has163819] at entry
    have noRepeat : ¬q∣k := by
      intro div
      obtain ⟨_, _, _, _, _, square, _, _⟩ := facts prime (hK5 e) balance
      have q5 : q∉({5}:Finset ℕ) := by simp only [Finset.mem_singleton]; omega
      apply square q qp (by omega) q5 r mem
      rw [shift]
      exact mul_dvd_mul (dvd_refl q) div
    rcases table k entry small noRepeat with hit | ⟨d, _, low, high, div⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨k, hit, formula⟩)
    · have impossible := (Nat.dvd_prime (formula ▸ (prime r mem).1)).mp div
      omega
  · exact Or.inr (formula ▸ Nat.sub_le_sub_right (Nat.mul_le_mul_left q (by omega : threshold≤k)) 1)

open Erdos1052.DenseSmallSupport (dense_square_append_digit)

private theorem binary_power_163819 : (2:ZMod 163819)^54606 = 113586 := by
  have step1 : (2:ZMod 163819)^1=2 := by norm_num
  have step3 : (2:ZMod 163819)^3=8 :=
    dense_square_append_digit (b:=2) (n:=1) (bit:=1) step1 (by decide +kernel)
  have step6 : (2:ZMod 163819)^6=64 :=
    dense_square_append_digit (b:=2) (n:=3) (bit:=0) step3 (by decide +kernel)
  have step13 : (2:ZMod 163819)^13=8192 :=
    dense_square_append_digit (b:=2) (n:=6) (bit:=1) step6 (by decide +kernel)
  have step26 : (2:ZMod 163819)^26=106893 :=
    dense_square_append_digit (b:=2) (n:=13) (bit:=0) step13 (by decide +kernel)
  have step53 : (2:ZMod 163819)^53=131674 :=
    dense_square_append_digit (b:=2) (n:=26) (bit:=1) step26 (by decide +kernel)
  have step106 : (2:ZMod 163819)^106=94592 :=
    dense_square_append_digit (b:=2) (n:=53) (bit:=0) step53 (by decide +kernel)
  have step213 : (2:ZMod 163819)^213=33006 :=
    dense_square_append_digit (b:=2) (n:=106) (bit:=1) step106 (by decide +kernel)
  have step426 : (2:ZMod 163819)^426=163505 :=
    dense_square_append_digit (b:=2) (n:=213) (bit:=0) step213 (by decide +kernel)
  have step853 : (2:ZMod 163819)^853=33373 :=
    dense_square_append_digit (b:=2) (n:=426) (bit:=1) step426 (by decide +kernel)
  have step1706 : (2:ZMod 163819)^1706=115567 :=
    dense_square_append_digit (b:=2) (n:=853) (bit:=0) step853 (by decide +kernel)
  have step3412 : (2:ZMod 163819)^3412=59876 :=
    dense_square_append_digit (b:=2) (n:=1706) (bit:=0) step1706 (by decide +kernel)
  have step6825 : (2:ZMod 163819)^6825=76941 :=
    dense_square_append_digit (b:=2) (n:=3412) (bit:=1) step3412 (by decide +kernel)
  have step13651 : (2:ZMod 163819)^13651=144375 :=
    dense_square_append_digit (b:=2) (n:=6825) (bit:=1) step6825 (by decide +kernel)
  have step27303 : (2:ZMod 163819)^27303=113587 :=
    dense_square_append_digit (b:=2) (n:=13651) (bit:=1) step13651 (by decide +kernel)
  have step54606 : (2:ZMod 163819)^54606=113586 :=
    dense_square_append_digit (b:=2) (n:=27303) (bit:=0) step27303 (by decide +kernel)
  exact step54606

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_163819_large_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1) (four : 4∣e)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (present : 163819∈P) :
    ∃ r∈P, 163819∣r+1 ∧ (r=524220799 ∨ r=819094999 ∨ 6551449447≤r) := by
  have pp := (prime _ present).1
  have nonzero : (2:ZMod 163819) ≠ 0 := by decide
  have period : (2:ZMod 163819)^(3*54606) = 1 :=
    @ZMod.pow_card_sub_one_eq_one 163819 ⟨pp⟩ (2:ZMod 163819) nonzero
  have short : (2:ZMod 163819)^54606 ≠ 1 := by
    rw [binary_power_163819]
    decide
  have nb := no_seed_of_three_in_order (b:=2) a3 period short
  have nf : ¬163819∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣163819-1) (five_power_order_divisor (b:=5) (v:=2)
      pp (by decide) (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  obtain ⟨r, hr, _, divides⟩ := five_simple_supplier_from_seed_exclusion prime balance present nb nf
  refine ⟨r, hr, divides, ?_⟩
  have table : ∀ k∈oddFour29179LargeCofactors true, k<39992 → (¬163819∣k) →
      k∈({3200,5000}:Finset ℕ) ∨
        ∃ d∈({5,7,11,13,17,19,23,37,43,47,83,227,241,331,787,9521,29803}:Finset ℕ),
          1<d ∧ d<163819*k-1 ∧ d∣163819*k-1 := by decide +kernel
  simpa [or_assoc] using supplier_cases_from_29179_large_cofactors prime balance no2mod3 no313
    classified present hr pp (by decide) (by decide) divides (by decide) table

private theorem binary_period_1310719 (pp : Nat.Prime 1310719) : (2:ZMod 1310719)^655359 = 1 := by
  let pf : Fact (Nat.Prime 1310719) := ⟨pp⟩
  calc
    _ = ((@legendreSym 1310719 pf 2 : ℤ) : ZMod 1310719) :=
      (@legendreSym.eq_pow 1310719 pf (2:ℤ)).symm
    _ = 1 := by
      rw [@legendreSym.at_two 1310719 pf (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      change ((1:ℤ) : ZMod 1310719) = 1
      norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_four_29179_1310719_large_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1) (four : 4∣e)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (has163819 : 163819∈P) (present : 1310719∈P) :
    ∃ r∈P, 1310719∣r+1 ∧ (r=10485751 ∨ r=26214379 ∨ r=65535949 ∨ 2684352511≤r) := by
  have pp := (prime _ present).1
  have nb := odd_binary_blocked_by_period (a:=a) (binary_period_1310719 pp) (by decide) (by decide)
  have nf : ¬1310719∣1+5^e := by
    intro seed
    exact (by decide : ¬8∣1310719-1) (five_power_order_divisor (b:=5) (v:=2)
      pp (by decide) (by simpa only [Nat.add_comm 1 (5^e)] using seed) four)
  obtain ⟨r, hr, _, divides⟩ := five_simple_supplier_from_seed_exclusion prime balance present nb nf
  refine ⟨r, hr, divides, ?_⟩
  have table : ∀ k∈oddFour29179LargeCofactors true, k<2048 → (¬1310719∣k) →
      k∈({8,20,50}:Finset ℕ) ∨ ∃ d∈({7,11,13,19,23,31,191,2131,15077}:Finset ℕ),
        1<d ∧ d<1310719*k-1 ∧ d∣1310719*k-1 := by decide +kernel
  simpa [or_assoc] using supplier_cases_from_29179_large_cofactors prime balance no2mod3 no313
    classified has163819 hr pp (by decide) (by decide) divides (by decide) table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_large_root_suppliers_if_two_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071 ∉ P) (no799999 : 799999 ∉ P) (no1249999 : 1249999 ∉ P) :
    (∃ r∈P, 163819∣r+1 ∧ (r=524220799 ∨ r=819094999 ∨ 6551449447≤r)) ∧
      (∃ s ∈ P, 1310719 ∣ s+1 ∧ (s=10485751 ∨ s=26214379 ∨ s=65535949 ∨ 2684352511 ≤ s)) := by
  have options := five_odd_four_29179_large_root_alternatives_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have roots := (options.resolve_left no799999).resolve_left no1249999
  have classified := five_odd_four_29179_support_up_to_255847_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  exact ⟨five_odd_four_29179_163819_large_supplier_cases prime balance a3 no2mod3 no313 fourDvd
      classified roots.1,
    five_odd_four_29179_1310719_large_supplier_cases prime balance no2mod3 no313 fourDvd classified
      roots.1 roots.2⟩

def oddFour29179LargeRootSupplierCofactorFloors : Finset (ℕ × ℕ) :=
  {(3124999,200), (3276799,20), (4999999,320), (7812499,8192), (10485751,500), (12499999,1250),
   (14939647,50), (19999999,32), (20479999,20), (63987199,50)}

private def largeRootCompositeWitnesses29179 : Finset ℕ :=
  {5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 67, 71, 79, 97, 109, 163, 173, 191, 211,
   229, 257, 313, 439, 991, 2383, 3079, 3343, 4943, 5653, 7649, 16001, 23063, 69473}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_four_29179_large_root_supplier_floor {a e r q cutoff : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (has163819 : 163819∈P) (qmem : q∈P) (mem : r∈P) (divides : q∣r+1)
    (select : (q,cutoff)∈oddFour29179LargeRootSupplierCofactorFloors) :
    q*cutoff-1≤r := by
  have checked : ∀ p∈oddFour29179LargeRootSupplierCofactorFloors,
      997≤p.1 ∧ p.1%6=1 ∧ p.2≤511696 ∧
        ∀ k∈oddFour29179LargeCofactors true, k<p.2 → (¬p.1∣k) →
          ∃ d∈largeRootCompositeWitnesses29179, 1<d ∧ d<p.1*k-1 ∧ d∣p.1*k-1 :=
    by decide +kernel
  obtain ⟨qmin, qres, cut, screened⟩ := checked (q,cutoff) select
  have table : ∀ k∈oddFour29179LargeCofactors true, k<cutoff → (¬q∣k) →
      k∈(∅ : Finset ℕ) ∨ ∃ d∈largeRootCompositeWitnesses29179,
        1<d ∧ d<q*k-1 ∧ d∣q*k-1 := by
    intro k hk small noRepeat
    exact Or.inr (screened k hk small noRepeat)
  simpa using supplier_cases_from_29179_large_cofactors prime balance no2mod3 no313
    classified has163819 mem (prime q qmem).1 qmin qres divides cut table

end Erdos1052.ForcedCore
