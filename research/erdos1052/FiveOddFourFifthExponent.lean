import research.erdos1052.FiveOddFour5839Next

/-! A factor of the fifth seed excludes multiples of three when the exponent is four modulo eight. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem fifth_seed_of_index {a e q d : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : e%8=4) (qprime : q.Prime) (q2 : q≠2) (q5 : q∉({5}:Finset ℕ))
    (coprime : Nat.Coprime 4 d) (period : (5:ZMod q)^(4*d)=-1) (divides : d∣e) : q∈P := by
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨m,hm⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd coprime fourDvd divides
  have oddM : Odd m := Nat.odd_iff.mpr (by
    by_contra! failure
    obtain ⟨j,hj⟩ := (show Even m from Nat.even_iff.mpr (by omega))
    have eight : 8∣e := ⟨d*j,by rw [hm,hj]; ring⟩
    have impossible := Nat.mod_eq_zero_of_dvd eight
    omega)
  have seed : q∣1+5^e := by
    apply (ZMod.natCast_eq_zero_iff (1+5^e) q).mp
    push_cast
    rw [hm,pow_mul,period,oddM.neg_one_pow]
    exact add_neg_cancel 1
  obtain ⟨_,_,_,_,_,_,fifthMem,_⟩ := facts prime (hK5 e) balance
  exact fifthMem q qprime q2 q5 seed


set_option maxRecDepth 16000 in
theorem five_odd_four_three_not_dvd_fifth_exponent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : e%8=4) (no2mod3 : ∀ p∈P,p%3≠2) : ¬3∣e := by
  intro three
  have p390001 := fifth_seed_of_index prime balance four (q:=390001) (d:=3)
    (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) three
  obtain ⟨close,_,_,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have p109 := close 109 (by norm_num) (by decide) (by decide) 390001 p390001 (by decide)
  have p11 := close 11 (by decide) (by decide) (by decide) 109 p109 (by decide)
  exact no2mod3 11 p11 (by decide)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_four_fifth_exponent_avoids_small_divisors {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (four : e%8=4) (no2mod3 : ∀ p∈P,p%3≠2) :
    ∀ d∈({3,5,13,17,19,29,37,41,43,47,53}:Finset ℕ), ¬d∣e := by
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  obtain ⟨close,_,_,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact five_odd_four_three_not_dvd_fifth_exponent prime balance four no2mod3
  · intro divides
    have p241 := fifth_seed_of_index prime balance four (q:=241) (d:=5)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    have p11 := close 11 (by norm_num) (by decide) (by decide) 241 p241 (by decide)
    exact no2mod3 11 p11 (by decide)
  · intro divides
    have p51169 := fifth_seed_of_index prime balance four (q:=51169) (d:=13)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    have p17 := close 17 (by norm_num) (by decide) (by decide) 51169 p51169 (by decide)
    exact no2mod3 17 p17 (by decide)
  · intro divides
    have p137 := fifth_seed_of_index prime balance four (q:=137) (d:=17)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    exact no2mod3 137 p137 (by decide)
  · intro divides
    have p457 := fifth_seed_of_index prime balance four (q:=457) (d:=19)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    have p229 := close 229 (by norm_num) (by decide) (by decide) 457 p457 (by decide)
    have p23 := close 23 (by norm_num) (by decide) (by decide) 229 p229 (by decide)
    exact no2mod3 23 p23 (by decide)
  · intro divides
    have p233 := fifth_seed_of_index prime balance four (q:=233) (d:=29)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    exact no2mod3 233 p233 (by decide)
  · intro divides
    have p3257 := fifth_seed_of_index prime balance four (q:=3257) (d:=37)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    exact no2mod3 3257 p3257 (by decide)
  · intro divides
    have p2953 := fifth_seed_of_index prime balance four (q:=2953) (d:=41)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    have p211 := close 211 (by norm_num) (by decide) (by decide) 2953 p2953 (by decide)
    have p53 := close 53 (by norm_num) (by decide) (by decide) 211 p211 (by decide)
    exact no2mod3 53 p53 (by decide)
  · intro divides
    have p18233 := fifth_seed_of_index prime balance four (q:=18233) (d:=43)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    exact no2mod3 18233 p18233 (by decide)
  · intro divides
    have p90617 := fifth_seed_of_index prime balance four (q:=90617) (d:=47)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    exact no2mod3 90617 p90617 (by decide)
  · intro divides
    have p24452081 := fifth_seed_of_index prime balance four (q:=24452081) (d:=53)
      (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) divides
    exact no2mod3 24452081 p24452081 (by decide)

end Erdos1052.ForcedCore
