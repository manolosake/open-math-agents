import research.erdos1052.FiveOddFourGate

/-!
# Additional excluded divisors of the exponent of five

The witness for each excluded divisor comes from the five-power seed. Its
residue or its forced shift is incompatible with the simple support.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem square_append_digit {p n bit : ℕ} {x y : ZMod p}
    (old : (5:ZMod p)^n=x) (next : x^2*(5:ZMod p)^bit=y) :
    (5:ZMod p)^(2*n+bit)=y := by
  rw [pow_add,mul_comm 2 n,pow_mul,old,next]

set_option maxRecDepth 12000 in
private theorem witness_exp_73 : 38907833 ∣ 1+5^(4*73) := by
  have h0 : (5:ZMod 38907833)^1=5 := by simp
  have h1 : (5:ZMod 38907833)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 38907833)^4=625 :=
    square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 38907833)^9=1953125 :=
    square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 38907833)^18=17686973 :=
    square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 38907833)^36=37269648 :=
    square_append_digit (n:=18) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 38907833)^73=28288749 :=
    square_append_digit (n:=36) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 38907833)^146=6744142 :=
    square_append_digit (n:=73) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 38907833)^292=38907832 :=
    square_append_digit (n:=146) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*73)) 38907833).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 38907833)+5^292=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_97 : 2558473 ∣ 1+5^(4*97) := by
  have h0 : (5:ZMod 2558473)^1=5 := by simp
  have h1 : (5:ZMod 2558473)^3=125 :=
    square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 2558473)^6=15625 :=
    square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 2558473)^12=1085690 :=
    square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 2558473)^24=1004851 :=
    square_append_digit (n:=12) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 2558473)^48=1136494 :=
    square_append_digit (n:=24) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 2558473)^97=630526 :=
    square_append_digit (n:=48) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 2558473)^194=1917206 :=
    square_append_digit (n:=97) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 2558473)^388=2558472 :=
    square_append_digit (n:=194) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*97)) 2558473).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2558473)+5^388=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_107 : 857 ∣ 1+5^(4*107) := by
  have h0 : (5:ZMod 857)^1=5 := by simp
  have h1 : (5:ZMod 857)^3=125 :=
    square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 857)^6=199 :=
    square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 857)^13=38 :=
    square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 857)^26=587 :=
    square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 857)^53=275 :=
    square_append_digit (n:=26) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 857)^107=188 :=
    square_append_digit (n:=53) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 857)^214=207 :=
    square_append_digit (n:=107) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 857)^428=856 :=
    square_append_digit (n:=214) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*107)) 857).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 857)+5^428=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_109 : 464777 ∣ 1+5^(4*109) := by
  have h0 : (5:ZMod 464777)^1=5 := by simp
  have h1 : (5:ZMod 464777)^3=125 :=
    square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 464777)^6=15625 :=
    square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 464777)^13=198723 :=
    square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 464777)^27=152073 :=
    square_append_digit (n:=13) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 464777)^54=288140 :=
    square_append_digit (n:=27) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 464777)^109=284018 :=
    square_append_digit (n:=54) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 464777)^218=457758 :=
    square_append_digit (n:=109) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 464777)^436=464776 :=
    square_append_digit (n:=218) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*109)) 464777).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 464777)+5^436=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_137 : 1097 ∣ 1+5^(4*137) := by
  have h0 : (5:ZMod 1097)^1=5 := by simp
  have h1 : (5:ZMod 1097)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 1097)^4=625 :=
    square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 1097)^8=93 :=
    square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 1097)^17=462 :=
    square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 1097)^34=626 :=
    square_append_digit (n:=17) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 1097)^68=247 :=
    square_append_digit (n:=34) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 1097)^137=79 :=
    square_append_digit (n:=68) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1097)^274=756 :=
    square_append_digit (n:=137) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1097)^548=1096 :=
    square_append_digit (n:=274) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*137)) 1097).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1097)+5^548=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_149 : 1193 ∣ 1+5^(4*149) := by
  have h0 : (5:ZMod 1193)^1=5 := by simp
  have h1 : (5:ZMod 1193)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 1193)^4=625 :=
    square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 1193)^9=184 :=
    square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 1193)^18=452 :=
    square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 1193)^37=312 :=
    square_append_digit (n:=18) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 1193)^74=711 :=
    square_append_digit (n:=37) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 1193)^149=831 :=
    square_append_digit (n:=74) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1193)^298=1007 :=
    square_append_digit (n:=149) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1193)^596=1192 :=
    square_append_digit (n:=298) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*149)) 1193).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1193)+5^596=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_151 : 110455897 ∣ 1+5^(4*151) := by
  have h0 : (5:ZMod 110455897)^1=5 := by simp
  have h1 : (5:ZMod 110455897)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 110455897)^4=625 :=
    square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 110455897)^9=1953125 :=
    square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 110455897)^18=102862730 :=
    square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 110455897)^37=91662999 :=
    square_append_digit (n:=18) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 110455897)^75=23499200 :=
    square_append_digit (n:=37) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 110455897)^151=32759189 :=
    square_append_digit (n:=75) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 110455897)^302=42174340 :=
    square_append_digit (n:=151) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 110455897)^604=110455896 :=
    square_append_digit (n:=302) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*151)) 110455897).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 110455897)+5^604=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_163 : 51524953 ∣ 1+5^(4*163) := by
  have h0 : (5:ZMod 51524953)^1=5 := by simp
  have h1 : (5:ZMod 51524953)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 51524953)^5=3125 :=
    square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 51524953)^10=9765625 :=
    square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 51524953)^20=50707784 :=
    square_append_digit (n:=10) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 51524953)^40=1783681 :=
    square_append_digit (n:=20) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 51524953)^81=33184350 :=
    square_append_digit (n:=40) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 51524953)^163=49852103 :=
    square_append_digit (n:=81) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 51524953)^326=3875164 :=
    square_append_digit (n:=163) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 51524953)^652=51524952 :=
    square_append_digit (n:=326) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*163)) 51524953).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 51524953)+5^652=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_173 : 13841 ∣ 1+5^(4*173) := by
  have h0 : (5:ZMod 13841)^1=5 := by simp
  have h1 : (5:ZMod 13841)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 13841)^5=3125 :=
    square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 13841)^10=7720 :=
    square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 13841)^21=9111 :=
    square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 13841)^43=1538 :=
    square_append_digit (n:=21) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 13841)^86=12474 :=
    square_append_digit (n:=43) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 13841)^173=770 :=
    square_append_digit (n:=86) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 13841)^346=11578 :=
    square_append_digit (n:=173) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 13841)^692=13840 :=
    square_append_digit (n:=346) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*173)) 13841).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 13841)+5^692=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_179 : 1433 ∣ 1+5^(4*179) := by
  have h0 : (5:ZMod 1433)^1=5 := by simp
  have h1 : (5:ZMod 1433)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 1433)^5=259 :=
    square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 1433)^11=83 :=
    square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 1433)^22=1157 :=
    square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 1433)^44=227 :=
    square_append_digit (n:=22) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 1433)^89=1138 :=
    square_append_digit (n:=44) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 1433)^179=926 :=
    square_append_digit (n:=89) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1433)^358=542 :=
    square_append_digit (n:=179) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1433)^716=1432 :=
    square_append_digit (n:=358) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*179)) 1433).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1433)+5^716=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem witness_exp_181 : 8689 ∣ 1+5^(4*181) := by
  have h0 : (5:ZMod 8689)^1=5 := by simp
  have h1 : (5:ZMod 8689)^2=25 :=
    square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 8689)^5=3125 :=
    square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 8689)^11=4634 :=
    square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 8689)^22=3437 :=
    square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 8689)^45=5712 :=
    square_append_digit (n:=22) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 8689)^90=8438 :=
    square_append_digit (n:=45) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 8689)^181=2201 :=
    square_append_digit (n:=90) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 8689)^362=4628 :=
    square_append_digit (n:=181) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 8689)^724=8688 :=
    square_append_digit (n:=362) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*181)) 8689).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 8689)+5^724=0
  rw [h9]
  decide +kernel

private theorem exponent_four_odd_level {e d : ℕ} (level : e%8=4) (odd : Odd d)
    (dvd : d∣e) : e%(2*(4*d))=4*d := by
  have e4 : e=4*(e/4) := by omega
  have d2 : ¬2∣d := by have := Nat.odd_iff.mp odd; omega
  have cop2 := Nat.prime_two.coprime_iff_not_dvd.mpr d2
  have cop4 : Nat.Coprime 4 d := cop2.pow_left 2
  have dh : d∣e/4 := cop4.symm.dvd_of_dvd_mul_left (e4 ▸ dvd)
  obtain ⟨k,hk⟩ := dh
  have oddK : k%2=1 := by
    have m : e/4%2=1 := by omega
    rw [hk,Nat.mul_mod,Nat.odd_iff.mp odd] at m
    omega
  have krep : k=2*(k/2)+1 := by omega
  have repr : e=4*d+(2*(4*d))*(k/2) := by
    calc
      e = 4*(d*k) := by rw [←hk,←e4]
      _ = 4*(d*(2*(k/2)+1)) := by rw [←krep]
      _ = _ := by ring
  have positive := odd.pos
  rw [repr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 4*d<2*(4*d))]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem five_odd_four_exponent_sieve {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p∈P, p%3≠2) (h13 : 13∈P) (h103 : 103∈P) (level : e%8=4) :
    ∀ d ∈ ({73,97,107,109,137,149,151,163,173,179,181}:Finset ℕ), ¬d∣e := by
  obtain ⟨close,_,unique,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have source {r d : ℕ} (witness : r∣1+5^(4*d)) (odd : Odd d) (de : d∣e) : r∣1+5^e :=
    witness.trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4*d) (exponent_four_odd_level level odd de))
  have badMod {r : ℕ} (odd : ¬2∣r) (five : ¬5∣r) (mod3 : r%3=2) (seed : r∣1+5^e) : False := by
    obtain ⟨c,cp,cd,c3⟩ := exists_prime_mod3 r mod3
    have c2 : c≠2 := fun h => odd (h ▸ cd)
    have c5 : c∉({5}:Finset ℕ) := fun h => five (Finset.mem_singleton.mp h ▸ cd)
    exact no2mod3 c (fromFive c cp c2 c5 (cd.trans seed)) c3
  have blocked {r c t : ℕ} (rp : r.Prime) (r2 : r≠2) (r5 : r∉({5}:Finset ℕ))
      (cp : c.Prime) (c2 : c≠2) (c5 : c∉({5}:Finset ℕ))
      (ht : t∈P) (old : c∣t+1) (new : c∣r+1) (diff : r≠t) (seed : r∣1+5^e) : False :=
    diff (unique c cp c2 c5 r (fromFive r rp r2 r5 seed) t ht new old)
  intro d hd div
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact badMod (by decide) (by decide) (by decide) (source (d:=73) witness_exp_73 (by decide) div)
  · have mem := fromFive 2558473 (by norm_num) (by decide) (by decide)
      (source (d:=97) witness_exp_97 (by decide) div)
    exact no2mod3 23 (close 23 (by decide) (by decide) (by decide) 2558473 mem (by decide)) (by decide)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=107) witness_exp_107 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=109) witness_exp_109 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=137) witness_exp_137 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=149) witness_exp_149 (by decide) div)
  · exact blocked (r:=110455897) (c:=7) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) h13 (by decide) (by decide) (by decide)
      (source (d:=151) witness_exp_151 (by decide) div)
  · exact blocked (r:=51524953) (c:=13) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) h103 (by decide) (by decide) (by decide)
      (source (d:=163) witness_exp_163 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=173) witness_exp_173 (by decide) div)
  · exact badMod (by decide) (by decide) (by decide) (source (d:=179) witness_exp_179 (by decide) div)
  · have mem := fromFive 8689 (by norm_num) (by decide) (by decide)
      (source (d:=181) witness_exp_181 (by decide) div)
    exact no2mod3 11 (close 11 (by decide) (by decide) (by decide) 8689 mem (by decide)) (by decide)

end Erdos1052.ForcedCore
