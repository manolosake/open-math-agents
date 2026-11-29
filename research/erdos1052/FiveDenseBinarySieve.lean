import research.erdos1052.FiveDenseSmallSupport

/-! Checked binary seed witnesses for the dense support case. -/

namespace Erdos1052.DenseSmallSupport

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)


set_option maxRecDepth 12000 in
private theorem dense_witness_2_11 : 397∣1+2^(18*11) := by
  have h0 : (2:ZMod 397)^1=2 := by simp
  have h1 : (2:ZMod 397)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 397)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 397)^12=126 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 397)^24=393 :=
    dense_square_append_digit (n:=12) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 397)^49=32 :=
    dense_square_append_digit (n:=24) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 397)^99=63 :=
    dense_square_append_digit (n:=49) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 397)^198=396 :=
    dense_square_append_digit (n:=99) (bit:=0) h6 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*11)) 397).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 397)+2^198=0
  rw [h7]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_19 : 229∣1+2^(18*19) := by
  have h0 : (2:ZMod 229)^1=2 := by simp
  have h1 : (2:ZMod 229)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 229)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 229)^10=108 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 229)^21=199 :=
    dense_square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 229)^42=213 :=
    dense_square_append_digit (n:=21) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 229)^85=54 :=
    dense_square_append_digit (n:=42) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 229)^171=107 :=
    dense_square_append_digit (n:=85) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 229)^342=228 :=
    dense_square_append_digit (n:=171) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*19)) 229).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 229)+2^342=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_29 : 349∣1+2^(18*29) := by
  have h0 : (2:ZMod 349)^1=2 := by simp
  have h1 : (2:ZMod 349)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 349)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 349)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 349)^16=273 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 349)^32=192 :=
    dense_square_append_digit (n:=16) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 349)^65=89 :=
    dense_square_append_digit (n:=32) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 349)^130=243 :=
    dense_square_append_digit (n:=65) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 349)^261=136 :=
    dense_square_append_digit (n:=130) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 349)^522=348 :=
    dense_square_append_digit (n:=261) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*29)) 349).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 349)+2^522=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_53 : 10177∣1+2^(18*53) := by
  have h0 : (2:ZMod 10177)^1=2 := by simp
  have h1 : (2:ZMod 10177)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 10177)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 10177)^14=6207 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 10177)^29=3631 :=
    dense_square_append_digit (n:=14) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 10177)^59=9892 :=
    dense_square_append_digit (n:=29) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 10177)^119=9795 :=
    dense_square_append_digit (n:=59) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 10177)^238=3446 :=
    dense_square_append_digit (n:=119) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 10177)^477=6891 :=
    dense_square_append_digit (n:=238) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 10177)^954=10176 :=
    dense_square_append_digit (n:=477) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*53)) 10177).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 10177)+2^954=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_83 : 997∣1+2^(18*83) := by
  have h0 : (2:ZMod 997)^1=2 := by simp
  have h1 : (2:ZMod 997)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 997)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 997)^11=54 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 997)^23=847 :=
    dense_square_append_digit (n:=11) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 997)^46=566 :=
    dense_square_append_digit (n:=23) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 997)^93=638 :=
    dense_square_append_digit (n:=46) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 997)^186=268 :=
    dense_square_append_digit (n:=93) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 997)^373=80 :=
    dense_square_append_digit (n:=186) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 997)^747=836 :=
    dense_square_append_digit (n:=373) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 997)^1494=996 :=
    dense_square_append_digit (n:=747) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*83)) 997).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 997)+2^1494=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_89 : 1069∣1+2^(18*89) := by
  have h0 : (2:ZMod 1069)^1=2 := by simp
  have h1 : (2:ZMod 1069)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 1069)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 1069)^12=889 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 1069)^25=660 :=
    dense_square_append_digit (n:=12) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 1069)^50=517 :=
    dense_square_append_digit (n:=25) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 1069)^100=39 :=
    dense_square_append_digit (n:=50) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 1069)^200=452 :=
    dense_square_append_digit (n:=100) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 1069)^400=125 :=
    dense_square_append_digit (n:=200) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 1069)^801=249 :=
    dense_square_append_digit (n:=400) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 1069)^1602=1068 :=
    dense_square_append_digit (n:=801) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*89)) 1069).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1069)+2^1602=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_113 : 2713∣1+2^(18*113) := by
  have h0 : (2:ZMod 2713)^1=2 := by simp
  have h1 : (2:ZMod 2713)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 2713)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 2713)^15=212 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 2713)^31=359 :=
    dense_square_append_digit (n:=15) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 2713)^63=27 :=
    dense_square_append_digit (n:=31) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 2713)^127=1458 :=
    dense_square_append_digit (n:=63) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 2713)^254=1485 :=
    dense_square_append_digit (n:=127) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 2713)^508=2269 :=
    dense_square_append_digit (n:=254) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 2713)^1017=887 :=
    dense_square_append_digit (n:=508) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 2713)^2034=2712 :=
    dense_square_append_digit (n:=1017) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*113)) 2713).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2713)+2^2034=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_131 : 9433∣1+2^(18*131) := by
  have h0 : (2:ZMod 9433)^1=2 := by simp
  have h1 : (2:ZMod 9433)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 9433)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 9433)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 9433)^18=7453 :=
    dense_square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 9433)^36=5705 :=
    dense_square_append_digit (n:=18) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 9433)^73=6350 :=
    dense_square_append_digit (n:=36) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 9433)^147=2283 :=
    dense_square_append_digit (n:=73) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 9433)^294=5073 :=
    dense_square_append_digit (n:=147) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 9433)^589=4210 :=
    dense_square_append_digit (n:=294) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 9433)^1179=8419 :=
    dense_square_append_digit (n:=589) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 9433)^2358=9432 :=
    dense_square_append_digit (n:=1179) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*131)) 9433).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 9433)+2^2358=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_149 : 1789∣1+2^(18*149) := by
  have h0 : (2:ZMod 1789)^1=2 := by simp
  have h1 : (2:ZMod 1789)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 1789)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 1789)^10=1024 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 1789)^20=222 :=
    dense_square_append_digit (n:=10) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 1789)^41=173 :=
    dense_square_append_digit (n:=20) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 1789)^83=821 :=
    dense_square_append_digit (n:=41) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 1789)^167=965 :=
    dense_square_append_digit (n:=83) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 1789)^335=101 :=
    dense_square_append_digit (n:=167) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 1789)^670=1256 :=
    dense_square_append_digit (n:=335) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 1789)^1341=1065 :=
    dense_square_append_digit (n:=670) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 1789)^2682=1788 :=
    dense_square_append_digit (n:=1341) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*149)) 1789).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1789)+2^2682=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_157 : 3769∣1+2^(18*157) := by
  have h0 : (2:ZMod 3769)^1=2 := by simp
  have h1 : (2:ZMod 3769)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 3769)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 3769)^11=2048 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 3769)^22=3176 :=
    dense_square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 3769)^44=1132 :=
    dense_square_append_digit (n:=22) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 3769)^88=3733 :=
    dense_square_append_digit (n:=44) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 3769)^176=1296 :=
    dense_square_append_digit (n:=88) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 3769)^353=1053 :=
    dense_square_append_digit (n:=176) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 3769)^706=723 :=
    dense_square_append_digit (n:=353) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 3769)^1413=1445 :=
    dense_square_append_digit (n:=706) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 3769)^2826=3768 :=
    dense_square_append_digit (n:=1413) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*157)) 3769).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 3769)+2^2826=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_167 : 709417∣1+2^(18*167) := by
  have h0 : (2:ZMod 709417)^1=2 := by simp
  have h1 : (2:ZMod 709417)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 709417)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 709417)^11=2048 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 709417)^23=585021 :=
    dense_square_append_digit (n:=11) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 709417)^46=561212 :=
    dense_square_append_digit (n:=23) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 709417)^93=215159 :=
    dense_square_append_digit (n:=46) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 709417)^187=68475 :=
    dense_square_append_digit (n:=93) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 709417)^375=577344 :=
    dense_square_append_digit (n:=187) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 709417)^751=264266 :=
    dense_square_append_digit (n:=375) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 709417)^1503=180884 :=
    dense_square_append_digit (n:=751) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 709417)^3006=709416 :=
    dense_square_append_digit (n:=1503) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*167)) 709417).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 709417)+2^3006=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_173 : 6229∣1+2^(18*173) := by
  have h0 : (2:ZMod 6229)^1=2 := by simp
  have h1 : (2:ZMod 6229)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 6229)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 6229)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 6229)^24=2519 :=
    dense_square_append_digit (n:=12) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 6229)^48=4239 :=
    dense_square_append_digit (n:=24) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 6229)^97=3141 :=
    dense_square_append_digit (n:=48) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 6229)^194=5374 :=
    dense_square_append_digit (n:=97) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 6229)^389=4464 :=
    dense_square_append_digit (n:=194) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 6229)^778=725 :=
    dense_square_append_digit (n:=389) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 6229)^1557=4778 :=
    dense_square_append_digit (n:=778) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 6229)^3114=6228 :=
    dense_square_append_digit (n:=1557) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*173)) 6229).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 6229)+2^3114=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_179 : 12889∣1+2^(18*179) := by
  have h0 : (2:ZMod 12889)^1=2 := by simp
  have h1 : (2:ZMod 12889)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 12889)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 12889)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 12889)^25=4365 :=
    dense_square_append_digit (n:=12) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 12889)^50=3283 :=
    dense_square_append_digit (n:=25) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 12889)^100=2885 :=
    dense_square_append_digit (n:=50) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 12889)^201=6751 :=
    dense_square_append_digit (n:=100) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 12889)^402=497 :=
    dense_square_append_digit (n:=201) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 12889)^805=4236 :=
    dense_square_append_digit (n:=402) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 12889)^1611=4416 :=
    dense_square_append_digit (n:=805) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 12889)^3222=12888 :=
    dense_square_append_digit (n:=1611) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*179)) 12889).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 12889)+2^3222=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_197 : 4729∣1+2^(18*197) := by
  have h0 : (2:ZMod 4729)^1=2 := by simp
  have h1 : (2:ZMod 4729)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 4729)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 4729)^13=3463 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 4729)^27=3979 :=
    dense_square_append_digit (n:=13) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 4729)^55=4227 :=
    dense_square_append_digit (n:=27) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 4729)^110=1367 :=
    dense_square_append_digit (n:=55) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 4729)^221=1468 :=
    dense_square_append_digit (n:=110) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 4729)^443=1929 :=
    dense_square_append_digit (n:=221) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 4729)^886=4047 :=
    dense_square_append_digit (n:=443) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 4729)^1773=3364 :=
    dense_square_append_digit (n:=886) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 4729)^3546=4728 :=
    dense_square_append_digit (n:=1773) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*197)) 4729).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 4729)+2^3546=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_211 : 53173∣1+2^(18*211) := by
  have h0 : (2:ZMod 53173)^1=2 := by simp
  have h1 : (2:ZMod 53173)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 53173)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 53173)^14=16384 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 53173)^29=36304 :=
    dense_square_append_digit (n:=14) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 53173)^59=15703 :=
    dense_square_append_digit (n:=29) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 53173)^118=21008 :=
    dense_square_append_digit (n:=59) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 53173)^237=328 :=
    dense_square_append_digit (n:=118) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 53173)^474=1238 :=
    dense_square_append_digit (n:=237) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 53173)^949=34427 :=
    dense_square_append_digit (n:=474) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 53173)^1899=37491 :=
    dense_square_append_digit (n:=949) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 53173)^3798=53172 :=
    dense_square_append_digit (n:=1899) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*211)) 53173).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 53173)+2^3798=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_227 : 5449∣1+2^(18*227) := by
  have h0 : (2:ZMod 5449)^1=2 := by simp
  have h1 : (2:ZMod 5449)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 5449)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 5449)^15=74 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 5449)^31=54 :=
    dense_square_append_digit (n:=15) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 5449)^63=383 :=
    dense_square_append_digit (n:=31) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 5449)^127=4581 :=
    dense_square_append_digit (n:=63) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 5449)^255=2924 :=
    dense_square_append_digit (n:=127) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 5449)^510=295 :=
    dense_square_append_digit (n:=255) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 5449)^1021=5131 :=
    dense_square_append_digit (n:=510) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 5449)^2043=635 :=
    dense_square_append_digit (n:=1021) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 5449)^4086=5448 :=
    dense_square_append_digit (n:=2043) (bit:=0) h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*227)) 5449).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 5449)+2^4086=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_229 : 2749∣1+2^(18*229) := by
  have h0 : (2:ZMod 2749)^1=2 := by simp
  have h1 : (2:ZMod 2749)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 2749)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 2749)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 2749)^16=2309 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 2749)^32=1170 :=
    dense_square_append_digit (n:=16) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 2749)^64=2647 :=
    dense_square_append_digit (n:=32) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 2749)^128=2157 :=
    dense_square_append_digit (n:=64) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 2749)^257=2682 :=
    dense_square_append_digit (n:=128) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 2749)^515=731 :=
    dense_square_append_digit (n:=257) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 2749)^1030=1055 :=
    dense_square_append_digit (n:=515) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 2749)^2061=2109 :=
    dense_square_append_digit (n:=1030) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 2749)^4122=2748 :=
    dense_square_append_digit (n:=2061) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*229)) 2749).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2749)+2^4122=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_233 : 8389∣1+2^(18*233) := by
  have h0 : (2:ZMod 8389)^1=2 := by simp
  have h1 : (2:ZMod 8389)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 8389)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 8389)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 8389)^16=6813 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 8389)^32=632 :=
    dense_square_append_digit (n:=16) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 8389)^65=1893 :=
    dense_square_append_digit (n:=32) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 8389)^131=2692 :=
    dense_square_append_digit (n:=65) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 8389)^262=7157 :=
    dense_square_append_digit (n:=131) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 8389)^524=7804 :=
    dense_square_append_digit (n:=262) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 8389)^1048=6665 :=
    dense_square_append_digit (n:=524) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 8389)^2097=4940 :=
    dense_square_append_digit (n:=1048) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 8389)^4194=8388 :=
    dense_square_append_digit (n:=2097) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*233)) 8389).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 8389)+2^4194=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_239 : 129061∣1+2^(18*239) := by
  have h0 : (2:ZMod 129061)^1=2 := by simp
  have h1 : (2:ZMod 129061)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 129061)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 129061)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 129061)^16=65536 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 129061)^33=21615 :=
    dense_square_append_digit (n:=16) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 129061)^67=14810 :=
    dense_square_append_digit (n:=33) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 129061)^134=61461 :=
    dense_square_append_digit (n:=67) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 129061)^268=97173 :=
    dense_square_append_digit (n:=134) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 129061)^537=74911 :=
    dense_square_append_digit (n:=268) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 129061)^1075=42221 :=
    dense_square_append_digit (n:=537) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 129061)^2151=44618 :=
    dense_square_append_digit (n:=1075) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 129061)^4302=129060 :=
    dense_square_append_digit (n:=2151) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*239)) 129061).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 129061)+2^4302=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_241 : 26029∣1+2^(18*241) := by
  have h0 : (2:ZMod 26029)^1=2 := by simp
  have h1 : (2:ZMod 26029)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 26029)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 26029)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 26029)^16=13478 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 26029)^33=186 :=
    dense_square_append_digit (n:=16) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 26029)^67=17134 :=
    dense_square_append_digit (n:=33) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 26029)^135=11759 :=
    dense_square_append_digit (n:=67) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 26029)^271=16066 :=
    dense_square_append_digit (n:=135) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 26029)^542=12792 :=
    dense_square_append_digit (n:=271) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 26029)^1084=16970 :=
    dense_square_append_digit (n:=542) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 26029)^2169=18117 :=
    dense_square_append_digit (n:=1084) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 26029)^4338=26028 :=
    dense_square_append_digit (n:=2169) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*241)) 26029).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 26029)+2^4338=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_263 : 119929∣1+2^(18*263) := by
  have h0 : (2:ZMod 119929)^1=2 := by simp
  have h1 : (2:ZMod 119929)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 119929)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 119929)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 119929)^18=22286 :=
    dense_square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 119929)^36=39807 :=
    dense_square_append_digit (n:=18) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 119929)^73=70673 :=
    dense_square_append_digit (n:=36) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 119929)^147=99661 :=
    dense_square_append_digit (n:=73) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 119929)^295=69998 :=
    dense_square_append_digit (n:=147) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 119929)^591=41418 :=
    dense_square_append_digit (n:=295) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 119929)^1183=92545 :=
    dense_square_append_digit (n:=591) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 119929)^2367=54767 :=
    dense_square_append_digit (n:=1183) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 119929)^4734=119928 :=
    dense_square_append_digit (n:=2367) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*263)) 119929).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 119929)+2^4734=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_269 : 2153∣1+2^(18*269) := by
  have h0 : (2:ZMod 2153)^1=2 := by simp
  have h1 : (2:ZMod 2153)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 2153)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 2153)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 2153)^18=1631 :=
    dense_square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 2153)^37=259 :=
    dense_square_append_digit (n:=18) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 2153)^75=676 :=
    dense_square_append_digit (n:=37) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 2153)^151=1080 :=
    dense_square_append_digit (n:=75) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 2153)^302=1627 :=
    dense_square_append_digit (n:=151) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 2153)^605=31 :=
    dense_square_append_digit (n:=302) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 2153)^1210=961 :=
    dense_square_append_digit (n:=605) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 2153)^2421=1921 :=
    dense_square_append_digit (n:=1210) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 2153)^4842=2152 :=
    dense_square_append_digit (n:=2421) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*269)) 2153).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2153)+2^4842=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_271 : 29269∣1+2^(18*271) := by
  have h0 : (2:ZMod 29269)^1=2 := by simp
  have h1 : (2:ZMod 29269)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 29269)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 29269)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 29269)^19=26715 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 29269)^38=25198 :=
    dense_square_append_digit (n:=19) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 29269)^76=6787 :=
    dense_square_append_digit (n:=38) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 29269)^152=23232 :=
    dense_square_append_digit (n:=76) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 29269)^304=5464 :=
    dense_square_append_digit (n:=152) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 29269)^609=1832 :=
    dense_square_append_digit (n:=304) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 29269)^1219=9847 :=
    dense_square_append_digit (n:=609) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 29269)^2439=19693 :=
    dense_square_append_digit (n:=1219) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 29269)^4878=29268 :=
    dense_square_append_digit (n:=2439) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*271)) 29269).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 29269)+2^4878=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_277 : 1109∣1+2^(18*277) := by
  have h0 : (2:ZMod 1109)^1=2 := by simp
  have h1 : (2:ZMod 1109)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 1109)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 1109)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 1109)^19=840 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 1109)^38=276 :=
    dense_square_append_digit (n:=19) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 1109)^77=419 :=
    dense_square_append_digit (n:=38) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 1109)^155=678 :=
    dense_square_append_digit (n:=77) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 1109)^311=7 :=
    dense_square_append_digit (n:=155) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 1109)^623=98 :=
    dense_square_append_digit (n:=311) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 1109)^1246=732 :=
    dense_square_append_digit (n:=623) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 1109)^2493=354 :=
    dense_square_append_digit (n:=1246) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 1109)^4986=1108 :=
    dense_square_append_digit (n:=2493) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*277)) 1109).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1109)+2^4986=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_281 : 3373∣1+2^(18*281) := by
  have h0 : (2:ZMod 3373)^1=2 := by simp
  have h1 : (2:ZMod 3373)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 3373)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 3373)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 3373)^19=1473 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 3373)^39=1780 :=
    dense_square_append_digit (n:=19) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 3373)^79=2306 :=
    dense_square_append_digit (n:=39) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 3373)^158=1788 :=
    dense_square_append_digit (n:=79) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 3373)^316=2713 :=
    dense_square_append_digit (n:=158) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 3373)^632=483 :=
    dense_square_append_digit (n:=316) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 3373)^1264=552 :=
    dense_square_append_digit (n:=632) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 3373)^2529=2268 :=
    dense_square_append_digit (n:=1264) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 3373)^5058=3372 :=
    dense_square_append_digit (n:=2529) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*281)) 3373).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 3373)+2^5058=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_283 : 346393∣1+2^(18*283) := by
  have h0 : (2:ZMod 346393)^1=2 := by simp
  have h1 : (2:ZMod 346393)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 346393)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 346393)^9=512 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 346393)^19=177895 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 346393)^39=333090 :=
    dense_square_append_digit (n:=19) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 346393)^79=272365 :=
    dense_square_append_digit (n:=39) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 346393)^159=68655 :=
    dense_square_append_digit (n:=79) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 346393)^318=139474 :=
    dense_square_append_digit (n:=159) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 346393)^636=258582 :=
    dense_square_append_digit (n:=318) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 346393)^1273=127082 :=
    dense_square_append_digit (n:=636) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 346393)^2547=254163 :=
    dense_square_append_digit (n:=1273) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 346393)^5094=346392 :=
    dense_square_append_digit (n:=2547) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*283)) 346393).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 346393)+2^5094=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_293 : 5861∣1+2^(18*293) := by
  have h0 : (2:ZMod 5861)^1=2 := by simp
  have h1 : (2:ZMod 5861)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 5861)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 5861)^10=1024 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 5861)^20=5318 :=
    dense_square_append_digit (n:=10) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 5861)^41=3598 :=
    dense_square_append_digit (n:=20) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 5861)^82=4516 :=
    dense_square_append_digit (n:=41) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 5861)^164=3837 :=
    dense_square_append_digit (n:=82) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 5861)^329=5335 :=
    dense_square_append_digit (n:=164) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 5861)^659=2418 :=
    dense_square_append_digit (n:=329) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 5861)^1318=3307 :=
    dense_square_append_digit (n:=659) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 5861)^2637=5107 :=
    dense_square_append_digit (n:=1318) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 5861)^5274=5860 :=
    dense_square_append_digit (n:=2637) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*293)) 5861).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 5861)+2^5274=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_307 : 1229∣1+2^(18*307) := by
  have h0 : (2:ZMod 1229)^1=2 := by simp
  have h1 : (2:ZMod 1229)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 1229)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 1229)^10=1024 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 1229)^21=478 :=
    dense_square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 1229)^43=1009 :=
    dense_square_append_digit (n:=21) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 1229)^86=469 :=
    dense_square_append_digit (n:=43) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 1229)^172=1199 :=
    dense_square_append_digit (n:=86) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 1229)^345=571 :=
    dense_square_append_digit (n:=172) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 1229)^690=356 :=
    dense_square_append_digit (n:=345) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 1229)^1381=298 :=
    dense_square_append_digit (n:=690) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 1229)^2763=632 :=
    dense_square_append_digit (n:=1381) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 1229)^5526=1228 :=
    dense_square_append_digit (n:=2763) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*307)) 1229).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1229)+2^5526=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_311 : 6221∣1+2^(18*311) := by
  have h0 : (2:ZMod 6221)^1=2 := by simp
  have h1 : (2:ZMod 6221)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 6221)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 6221)^10=1024 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 6221)^21=675 :=
    dense_square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 6221)^43=2984 :=
    dense_square_append_digit (n:=21) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 6221)^87=4010 :=
    dense_square_append_digit (n:=43) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 6221)^174=5036 :=
    dense_square_append_digit (n:=87) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 6221)^349=2779 :=
    dense_square_append_digit (n:=174) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 6221)^699=5160 :=
    dense_square_append_digit (n:=349) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 6221)^1399=5661 :=
    dense_square_append_digit (n:=699) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 6221)^2799=5100 :=
    dense_square_append_digit (n:=1399) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 6221)^5598=6220 :=
    dense_square_append_digit (n:=2799) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*311)) 6221).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 6221)+2^5598=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_313 : 42569∣1+2^(18*313) := by
  have h0 : (2:ZMod 42569)^1=2 := by simp
  have h1 : (2:ZMod 42569)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 42569)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 42569)^11=2048 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 42569)^22=22542 :=
    dense_square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 42569)^44=38180 :=
    dense_square_append_digit (n:=22) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 42569)^88=22133 :=
    dense_square_append_digit (n:=44) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 42569)^176=28206 :=
    dense_square_append_digit (n:=88) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 42569)^352=6395 :=
    dense_square_append_digit (n:=176) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 42569)^704=29785 :=
    dense_square_append_digit (n:=352) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 42569)^1408=8265 :=
    dense_square_append_digit (n:=704) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 42569)^2817=16529 :=
    dense_square_append_digit (n:=1408) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 42569)^5634=42568 :=
    dense_square_append_digit (n:=2817) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*313)) 42569).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 42569)+2^5634=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_317 : 15217∣1+2^(18*317) := by
  have h0 : (2:ZMod 15217)^1=2 := by simp
  have h1 : (2:ZMod 15217)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 15217)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 15217)^11=2048 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 15217)^22=9629 :=
    dense_square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 15217)^44=460 :=
    dense_square_append_digit (n:=22) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 15217)^89=12341 :=
    dense_square_append_digit (n:=44) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 15217)^178=8545 :=
    dense_square_append_digit (n:=89) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 15217)^356=5859 :=
    dense_square_append_digit (n:=178) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 15217)^713=11875 :=
    dense_square_append_digit (n:=356) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 15217)^1426=14903 :=
    dense_square_append_digit (n:=713) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 15217)^2853=14588 :=
    dense_square_append_digit (n:=1426) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 15217)^5706=15216 :=
    dense_square_append_digit (n:=2853) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*317)) 15217).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 15217)+2^5706=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_331 : 589181∣1+2^(18*331) := by
  have h0 : (2:ZMod 589181)^1=2 := by simp
  have h1 : (2:ZMod 589181)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 589181)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 589181)^11=2048 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 589181)^23=140074 :=
    dense_square_append_digit (n:=11) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 589181)^46=408995 :=
    dense_square_append_digit (n:=23) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 589181)^93=351182 :=
    dense_square_append_digit (n:=46) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 589181)^186=251842 :=
    dense_square_append_digit (n:=93) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 589181)^372=236676 :=
    dense_square_append_digit (n:=186) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 589181)^744=323763 :=
    dense_square_append_digit (n:=372) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 589181)^1489=220194 :=
    dense_square_append_digit (n:=744) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 589181)^2979=440387 :=
    dense_square_append_digit (n:=1489) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 589181)^5958=589180 :=
    dense_square_append_digit (n:=2979) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*331)) 589181).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 589181)+2^5958=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_337 : 5393∣1+2^(18*337) := by
  have h0 : (2:ZMod 5393)^1=2 := by simp
  have h1 : (2:ZMod 5393)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 5393)^5=32 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 5393)^11=2048 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 5393)^23=2493 :=
    dense_square_append_digit (n:=11) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 5393)^47=4626 :=
    dense_square_append_digit (n:=23) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 5393)^94=452 :=
    dense_square_append_digit (n:=47) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 5393)^189=4133 :=
    dense_square_append_digit (n:=94) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 5393)^379=4116 :=
    dense_square_append_digit (n:=189) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 5393)^758=2043 :=
    dense_square_append_digit (n:=379) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 5393)^1516=5060 :=
    dense_square_append_digit (n:=758) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 5393)^3033=665 :=
    dense_square_append_digit (n:=1516) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 5393)^6066=5392 :=
    dense_square_append_digit (n:=3033) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*337)) 5393).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 5393)+2^6066=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_347 : 2777∣1+2^(18*347) := by
  have h0 : (2:ZMod 2777)^1=2 := by simp
  have h1 : (2:ZMod 2777)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 2777)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 2777)^12=1319 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 2777)^24=1359 :=
    dense_square_append_digit (n:=12) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 2777)^48=176 :=
    dense_square_append_digit (n:=24) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 2777)^97=858 :=
    dense_square_append_digit (n:=48) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 2777)^195=518 :=
    dense_square_append_digit (n:=97) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 2777)^390=1732 :=
    dense_square_append_digit (n:=195) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 2777)^780=664 :=
    dense_square_append_digit (n:=390) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 2777)^1561=1483 :=
    dense_square_append_digit (n:=780) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 2777)^3123=2587 :=
    dense_square_append_digit (n:=1561) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 2777)^6246=2776 :=
    dense_square_append_digit (n:=3123) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*347)) 2777).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2777)+2^6246=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_349 : 8377∣1+2^(18*349) := by
  have h0 : (2:ZMod 8377)^1=2 := by simp
  have h1 : (2:ZMod 8377)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 8377)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 8377)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 8377)^24=6462 :=
    dense_square_append_digit (n:=12) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 8377)^49=4575 :=
    dense_square_append_digit (n:=24) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 8377)^98=4879 :=
    dense_square_append_digit (n:=49) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 8377)^196=5584 :=
    dense_square_append_digit (n:=98) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 8377)^392=1862 :=
    dense_square_append_digit (n:=196) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 8377)^785=6309 :=
    dense_square_append_digit (n:=392) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 8377)^1570=4354 :=
    dense_square_append_digit (n:=785) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 8377)^3141=330 :=
    dense_square_append_digit (n:=1570) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 8377)^6282=8376 :=
    dense_square_append_digit (n:=3141) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*349)) 8377).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 8377)+2^6282=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_353 : 76249∣1+2^(18*353) := by
  have h0 : (2:ZMod 76249)^1=2 := by simp
  have h1 : (2:ZMod 76249)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 76249)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 76249)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 76249)^24=2436 :=
    dense_square_append_digit (n:=12) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 76249)^49=49597 :=
    dense_square_append_digit (n:=24) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 76249)^99=63089 :=
    dense_square_append_digit (n:=49) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 76249)^198=24121 :=
    dense_square_append_digit (n:=99) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 76249)^397=9293 :=
    dense_square_append_digit (n:=198) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 76249)^794=45981 :=
    dense_square_append_digit (n:=397) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 76249)^1588=20089 :=
    dense_square_append_digit (n:=794) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 76249)^3177=40177 :=
    dense_square_append_digit (n:=1588) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 76249)^6354=76248 :=
    dense_square_append_digit (n:=3177) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*353)) 76249).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 76249)+2^6354=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_359 : 64621∣1+2^(18*359) := by
  have h0 : (2:ZMod 64621)^1=2 := by simp
  have h1 : (2:ZMod 64621)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 64621)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 64621)^12=4096 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 64621)^25=16133 :=
    dense_square_append_digit (n:=12) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 64621)^50=44922 :=
    dense_square_append_digit (n:=25) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 64621)^100=1496 :=
    dense_square_append_digit (n:=50) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 64621)^201=17183 :=
    dense_square_append_digit (n:=100) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 64621)^403=4280 :=
    dense_square_append_digit (n:=201) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 64621)^807=61314 :=
    dense_square_append_digit (n:=403) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 64621)^1615=30600 :=
    dense_square_append_digit (n:=807) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 64621)^3231=3420 :=
    dense_square_append_digit (n:=1615) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 64621)^6462=64620 :=
    dense_square_append_digit (n:=3231) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*359)) 64621).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 64621)+2^6462=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_373 : 1493∣1+2^(18*373) := by
  have h0 : (2:ZMod 1493)^1=2 := by simp
  have h1 : (2:ZMod 1493)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 1493)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 1493)^13=727 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 1493)^26=7 :=
    dense_square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 1493)^52=49 :=
    dense_square_append_digit (n:=26) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 1493)^104=908 :=
    dense_square_append_digit (n:=52) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 1493)^209=656 :=
    dense_square_append_digit (n:=104) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 1493)^419=704 :=
    dense_square_append_digit (n:=209) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 1493)^839=1373 :=
    dense_square_append_digit (n:=419) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 1493)^1678=963 :=
    dense_square_append_digit (n:=839) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 1493)^3357=432 :=
    dense_square_append_digit (n:=1678) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 1493)^6714=1492 :=
    dense_square_append_digit (n:=3357) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*373)) 1493).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1493)+2^6714=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_379 : 4549∣1+2^(18*379) := by
  have h0 : (2:ZMod 4549)^1=2 := by simp
  have h1 : (2:ZMod 4549)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 4549)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 4549)^13=3643 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 4549)^26=2016 :=
    dense_square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 4549)^53=3998 :=
    dense_square_append_digit (n:=26) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 4549)^106=3367 :=
    dense_square_append_digit (n:=53) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 4549)^213=1162 :=
    dense_square_append_digit (n:=106) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 4549)^426=3740 :=
    dense_square_append_digit (n:=213) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 4549)^852=3974 :=
    dense_square_append_digit (n:=426) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 4549)^1705=1645 :=
    dense_square_append_digit (n:=852) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 4549)^3411=3289 :=
    dense_square_append_digit (n:=1705) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 4549)^6822=4548 :=
    dense_square_append_digit (n:=3411) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*379)) 4549).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 4549)+2^6822=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_383 : 4597∣1+2^(18*383) := by
  have h0 : (2:ZMod 4597)^1=2 := by simp
  have h1 : (2:ZMod 4597)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 4597)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 4597)^13=3595 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 4597)^26=1858 :=
    dense_square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 4597)^53=4231 :=
    dense_square_append_digit (n:=26) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 4597)^107=1286 :=
    dense_square_append_digit (n:=53) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 4597)^215=2349 :=
    dense_square_append_digit (n:=107) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 4597)^430=1401 :=
    dense_square_append_digit (n:=215) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 4597)^861=4361 :=
    dense_square_append_digit (n:=430) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 4597)^1723=1064 :=
    dense_square_append_digit (n:=861) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 4597)^3447=2468 :=
    dense_square_append_digit (n:=1723) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 4597)^6894=4596 :=
    dense_square_append_digit (n:=3447) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*383)) 4597).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 4597)+2^6894=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_389 : 17117∣1+2^(18*389) := by
  have h0 : (2:ZMod 17117)^1=2 := by simp
  have h1 : (2:ZMod 17117)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 17117)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 17117)^13=8192 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 17117)^27=3331 :=
    dense_square_append_digit (n:=13) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 17117)^54=3745 :=
    dense_square_append_digit (n:=27) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 17117)^109=12404 :=
    dense_square_append_digit (n:=54) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 17117)^218=11620 :=
    dense_square_append_digit (n:=109) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 17117)^437=11008 :=
    dense_square_append_digit (n:=218) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 17117)^875=9642 :=
    dense_square_append_digit (n:=437) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 17117)^1750=5737 :=
    dense_square_append_digit (n:=875) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 17117)^3501=11473 :=
    dense_square_append_digit (n:=1750) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 17117)^7002=17116 :=
    dense_square_append_digit (n:=3501) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*389)) 17117).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 17117)+2^7002=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_397 : 11117∣1+2^(18*397) := by
  have h0 : (2:ZMod 11117)^1=2 := by simp
  have h1 : (2:ZMod 11117)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 11117)^6=64 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 11117)^13=8192 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 11117)^27=2187 :=
    dense_square_append_digit (n:=13) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 11117)^55=5318 :=
    dense_square_append_digit (n:=27) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 11117)^111=10069 :=
    dense_square_append_digit (n:=55) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 11117)^223=6559 :=
    dense_square_append_digit (n:=111) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 11117)^446=8808 :=
    dense_square_append_digit (n:=223) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 11117)^893=1759 :=
    dense_square_append_digit (n:=446) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 11117)^1786=3555 :=
    dense_square_append_digit (n:=893) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 11117)^3573=7109 :=
    dense_square_append_digit (n:=1786) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 11117)^7146=11116 :=
    dense_square_append_digit (n:=3573) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*397)) 11117).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 11117)+2^7146=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_401 : 3209∣1+2^(18*401) := by
  have h0 : (2:ZMod 3209)^1=2 := by simp
  have h1 : (2:ZMod 3209)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 3209)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 3209)^14=339 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 3209)^28=2606 :=
    dense_square_append_digit (n:=14) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 3209)^56=992 :=
    dense_square_append_digit (n:=28) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 3209)^112=2110 :=
    dense_square_append_digit (n:=56) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 3209)^225=2434 :=
    dense_square_append_digit (n:=112) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 3209)^451=1084 :=
    dense_square_append_digit (n:=225) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 3209)^902=562 :=
    dense_square_append_digit (n:=451) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 3209)^1804=1362 :=
    dense_square_append_digit (n:=902) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 3209)^3609=484 :=
    dense_square_append_digit (n:=1804) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 3209)^7218=3208 :=
    dense_square_append_digit (n:=3609) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*401)) 3209).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 3209)+2^7218=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_409 : 1637∣1+2^(18*409) := by
  have h0 : (2:ZMod 1637)^1=2 := by simp
  have h1 : (2:ZMod 1637)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 1637)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 1637)^14=14 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 1637)^28=196 :=
    dense_square_append_digit (n:=14) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 1637)^57=1530 :=
    dense_square_append_digit (n:=28) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 1637)^115=1617 :=
    dense_square_append_digit (n:=57) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 1637)^230=400 :=
    dense_square_append_digit (n:=115) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 1637)^460=1211 :=
    dense_square_append_digit (n:=230) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 1637)^920=1406 :=
    dense_square_append_digit (n:=460) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 1637)^1840=977 :=
    dense_square_append_digit (n:=920) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 1637)^3681=316 :=
    dense_square_append_digit (n:=1840) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 1637)^7362=1636 :=
    dense_square_append_digit (n:=3681) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*409)) 1637).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1637)+2^7362=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_419 : 30169∣1+2^(18*419) := by
  have h0 : (2:ZMod 30169)^1=2 := by simp
  have h1 : (2:ZMod 30169)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 30169)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 30169)^14=16384 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 30169)^29=13557 :=
    dense_square_append_digit (n:=14) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 30169)^58=2701 :=
    dense_square_append_digit (n:=29) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 30169)^117=19175 :=
    dense_square_append_digit (n:=58) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 30169)^235=22044 :=
    dense_square_append_digit (n:=117) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 30169)^471=11706 :=
    dense_square_append_digit (n:=235) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 30169)^942=2838 :=
    dense_square_append_digit (n:=471) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 30169)^1885=28411 :=
    dense_square_append_digit (n:=942) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 30169)^3771=26652 :=
    dense_square_append_digit (n:=1885) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 30169)^7542=30168 :=
    dense_square_append_digit (n:=3771) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*419)) 30169).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 30169)+2^7542=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_421 : 30313∣1+2^(18*421) := by
  have h0 : (2:ZMod 30313)^1=2 := by simp
  have h1 : (2:ZMod 30313)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 30313)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 30313)^14=16384 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 30313)^29=27682 :=
    dense_square_append_digit (n:=14) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 30313)^59=21594 :=
    dense_square_append_digit (n:=29) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 30313)^118=26270 :=
    dense_square_append_digit (n:=59) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 30313)^236=7142 :=
    dense_square_append_digit (n:=118) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 30313)^473=13083 :=
    dense_square_append_digit (n:=236) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 30313)^947=5069 :=
    dense_square_append_digit (n:=473) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 30313)^1894=19650 :=
    dense_square_append_digit (n:=947) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 30313)^3789=21325 :=
    dense_square_append_digit (n:=1894) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 30313)^7578=30312 :=
    dense_square_append_digit (n:=3789) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*421)) 30313).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 30313)+2^7578=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_431 : 91373∣1+2^(18*431) := by
  have h0 : (2:ZMod 91373)^1=2 := by simp
  have h1 : (2:ZMod 91373)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 91373)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 91373)^15=32768 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 91373)^30=17701 :=
    dense_square_append_digit (n:=15) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 91373)^60=7384 :=
    dense_square_append_digit (n:=30) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 91373)^121=38923 :=
    dense_square_append_digit (n:=60) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 91373)^242=35589 :=
    dense_square_append_digit (n:=121) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 91373)^484=55768 :=
    dense_square_append_digit (n:=242) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 91373)^969=14046 :=
    dense_square_append_digit (n:=484) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 91373)^1939=31618 :=
    dense_square_append_digit (n:=969) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 91373)^3879=63235 :=
    dense_square_append_digit (n:=1939) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 91373)^7758=91372 :=
    dense_square_append_digit (n:=3879) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*431)) 91373).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 91373)+2^7758=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_433 : 1733∣1+2^(18*433) := by
  have h0 : (2:ZMod 1733)^1=2 := by simp
  have h1 : (2:ZMod 1733)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 1733)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 1733)^15=1574 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 1733)^30=1019 :=
    dense_square_append_digit (n:=15) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 1733)^60=294 :=
    dense_square_append_digit (n:=30) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 1733)^121=1305 :=
    dense_square_append_digit (n:=60) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 1733)^243=705 :=
    dense_square_append_digit (n:=121) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 1733)^487=1041 :=
    dense_square_append_digit (n:=243) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 1733)^974=556 :=
    dense_square_append_digit (n:=487) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 1733)^1948=662 :=
    dense_square_append_digit (n:=974) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 1733)^3897=1323 :=
    dense_square_append_digit (n:=1948) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 1733)^7794=1732 :=
    dense_square_append_digit (n:=3897) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*433)) 1733).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1733)+2^7794=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_439 : 695377∣1+2^(18*439) := by
  have h0 : (2:ZMod 695377)^1=2 := by simp
  have h1 : (2:ZMod 695377)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 695377)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 695377)^15=32768 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 695377)^30=79736 :=
    dense_square_append_digit (n:=15) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 695377)^61=690947 :=
    dense_square_append_digit (n:=30) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 695377)^123=308688 :=
    dense_square_append_digit (n:=61) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 695377)^246=75657 :=
    dense_square_append_digit (n:=123) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 695377)^493=667124 :=
    dense_square_append_digit (n:=246) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 695377)^987=573803 :=
    dense_square_append_digit (n:=493) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 695377)^1975=694059 :=
    dense_square_append_digit (n:=987) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 695377)^3951=692740 :=
    dense_square_append_digit (n:=1975) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 695377)^7902=695376 :=
    dense_square_append_digit (n:=3951) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*439)) 695377).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 695377)+2^7902=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_449 : 3593∣1+2^(18*449) := by
  have h0 : (2:ZMod 3593)^1=2 := by simp
  have h1 : (2:ZMod 3593)^3=8 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (2:ZMod 3593)^7=128 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (2:ZMod 3593)^15=431 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (2:ZMod 3593)^31=1443 :=
    dense_square_append_digit (n:=15) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 3593)^63=211 :=
    dense_square_append_digit (n:=31) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 3593)^126=1405 :=
    dense_square_append_digit (n:=63) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 3593)^252=1468 :=
    dense_square_append_digit (n:=126) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 3593)^505=2041 :=
    dense_square_append_digit (n:=252) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 3593)^1010=1394 :=
    dense_square_append_digit (n:=505) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 3593)^2020=3016 :=
    dense_square_append_digit (n:=1010) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 3593)^4041=1153 :=
    dense_square_append_digit (n:=2020) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 3593)^8082=3592 :=
    dense_square_append_digit (n:=4041) (bit:=0) h11 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*449)) 3593).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 3593)+2^8082=0
  rw [h12]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_457 : 16453∣1+2^(18*457) := by
  have h0 : (2:ZMod 16453)^1=2 := by simp
  have h1 : (2:ZMod 16453)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 16453)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 16453)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 16453)^16=16177 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 16453)^32=10364 :=
    dense_square_append_digit (n:=16) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 16453)^64=7312 :=
    dense_square_append_digit (n:=32) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 16453)^128=9547 :=
    dense_square_append_digit (n:=64) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 16453)^257=7631 :=
    dense_square_append_digit (n:=128) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 16453)^514=4994 :=
    dense_square_append_digit (n:=257) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 16453)^1028=13741 :=
    dense_square_append_digit (n:=514) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 16453)^2056=453 :=
    dense_square_append_digit (n:=1028) (bit:=0) h10 (by decide +kernel)
  have h12 : (2:ZMod 16453)^4113=15546 :=
    dense_square_append_digit (n:=2056) (bit:=1) h11 (by decide +kernel)
  have h13 : (2:ZMod 16453)^8226=16452 :=
    dense_square_append_digit (n:=4113) (bit:=0) h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*457)) 16453).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 16453)+2^8226=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_461 : 14753∣1+2^(18*461) := by
  have h0 : (2:ZMod 14753)^1=2 := by simp
  have h1 : (2:ZMod 14753)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 14753)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 14753)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 14753)^16=6524 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 14753)^32=171 :=
    dense_square_append_digit (n:=16) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 14753)^64=14488 :=
    dense_square_append_digit (n:=32) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 14753)^129=7673 :=
    dense_square_append_digit (n:=64) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 14753)^259=6165 :=
    dense_square_append_digit (n:=129) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 14753)^518=3497 :=
    dense_square_append_digit (n:=259) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 14753)^1037=12297 :=
    dense_square_append_digit (n:=518) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 14753)^2074=12712 :=
    dense_square_append_digit (n:=1037) (bit:=0) h10 (by decide +kernel)
  have h12 : (2:ZMod 14753)^4149=10670 :=
    dense_square_append_digit (n:=2074) (bit:=1) h11 (by decide +kernel)
  have h13 : (2:ZMod 14753)^8298=14752 :=
    dense_square_append_digit (n:=4149) (bit:=0) h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*461)) 14753).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 14753)+2^8298=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_463 : 5557∣1+2^(18*463) := by
  have h0 : (2:ZMod 5557)^1=2 := by simp
  have h1 : (2:ZMod 5557)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 5557)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 5557)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 5557)^16=4409 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 5557)^32=895 :=
    dense_square_append_digit (n:=16) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 5557)^65=1634 :=
    dense_square_append_digit (n:=32) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 5557)^130=2596 :=
    dense_square_append_digit (n:=65) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 5557)^260=4132 :=
    dense_square_append_digit (n:=130) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 5557)^520=2320 :=
    dense_square_append_digit (n:=260) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 5557)^1041=891 :=
    dense_square_append_digit (n:=520) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 5557)^2083=4017 :=
    dense_square_append_digit (n:=1041) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 5557)^4167=3079 :=
    dense_square_append_digit (n:=2083) (bit:=1) h11 (by decide +kernel)
  have h13 : (2:ZMod 5557)^8334=5556 :=
    dense_square_append_digit (n:=4167) (bit:=0) h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*463)) 5557).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 5557)+2^8334=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_467 : 252181∣1+2^(18*467) := by
  have h0 : (2:ZMod 252181)^1=2 := by simp
  have h1 : (2:ZMod 252181)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 252181)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 252181)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 252181)^16=65536 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 252181)^32=72685 :=
    dense_square_append_digit (n:=16) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 252181)^65=86731 :=
    dense_square_append_digit (n:=32) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 252181)^131=170805 :=
    dense_square_append_digit (n:=65) (bit:=1) h6 (by decide +kernel)
  have h8 : (2:ZMod 252181)^262=32497 :=
    dense_square_append_digit (n:=131) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 252181)^525=94143 :=
    dense_square_append_digit (n:=262) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 252181)^1050=3204 :=
    dense_square_append_digit (n:=525) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 252181)^2101=104571 :=
    dense_square_append_digit (n:=1050) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 252181)^4203=43038 :=
    dense_square_append_digit (n:=2101) (bit:=1) h11 (by decide +kernel)
  have h13 : (2:ZMod 252181)^8406=252180 :=
    dense_square_append_digit (n:=4203) (bit:=0) h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*467)) 252181).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 252181)+2^8406=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_479 : 5749∣1+2^(18*479) := by
  have h0 : (2:ZMod 5749)^1=2 := by simp
  have h1 : (2:ZMod 5749)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 5749)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 5749)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 5749)^16=2297 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (2:ZMod 5749)^33=3003 :=
    dense_square_append_digit (n:=16) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 5749)^67=1405 :=
    dense_square_append_digit (n:=33) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 5749)^134=2118 :=
    dense_square_append_digit (n:=67) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 5749)^269=3408 :=
    dense_square_append_digit (n:=134) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 5749)^538=1484 :=
    dense_square_append_digit (n:=269) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 5749)^1077=778 :=
    dense_square_append_digit (n:=538) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 5749)^2155=3278 :=
    dense_square_append_digit (n:=1077) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 5749)^4311=806 :=
    dense_square_append_digit (n:=2155) (bit:=1) h11 (by decide +kernel)
  have h13 : (2:ZMod 5749)^8622=5748 :=
    dense_square_append_digit (n:=4311) (bit:=0) h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*479)) 5749).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 5749)+2^8622=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_487 : 1949∣1+2^(18*487) := by
  have h0 : (2:ZMod 1949)^1=2 := by simp
  have h1 : (2:ZMod 1949)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 1949)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 1949)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 1949)^17=489 :=
    dense_square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 1949)^34=1343 :=
    dense_square_append_digit (n:=17) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 1949)^68=824 :=
    dense_square_append_digit (n:=34) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 1949)^136=724 :=
    dense_square_append_digit (n:=68) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 1949)^273=1739 :=
    dense_square_append_digit (n:=136) (bit:=1) h7 (by decide +kernel)
  have h9 : (2:ZMod 1949)^547=495 :=
    dense_square_append_digit (n:=273) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 1949)^1095=851 :=
    dense_square_append_digit (n:=547) (bit:=1) h9 (by decide +kernel)
  have h11 : (2:ZMod 1949)^2191=295 :=
    dense_square_append_digit (n:=1095) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 1949)^4383=589 :=
    dense_square_append_digit (n:=2191) (bit:=1) h11 (by decide +kernel)
  have h13 : (2:ZMod 1949)^8766=1948 :=
    dense_square_append_digit (n:=4383) (bit:=0) h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*487)) 1949).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1949)+2^8766=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_491 : 3929∣1+2^(18*491) := by
  have h0 : (2:ZMod 3929)^1=2 := by simp
  have h1 : (2:ZMod 3929)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 3929)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 3929)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 3929)^17=1415 :=
    dense_square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 3929)^34=2364 :=
    dense_square_append_digit (n:=17) (bit:=0) h4 (by decide +kernel)
  have h6 : (2:ZMod 3929)^69=2916 :=
    dense_square_append_digit (n:=34) (bit:=1) h5 (by decide +kernel)
  have h7 : (2:ZMod 3929)^138=700 :=
    dense_square_append_digit (n:=69) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 3929)^276=2804 :=
    dense_square_append_digit (n:=138) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 3929)^552=487 :=
    dense_square_append_digit (n:=276) (bit:=0) h8 (by decide +kernel)
  have h10 : (2:ZMod 3929)^1104=1429 :=
    dense_square_append_digit (n:=552) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 3929)^2209=1851 :=
    dense_square_append_digit (n:=1104) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 3929)^4419=226 :=
    dense_square_append_digit (n:=2209) (bit:=1) h11 (by decide +kernel)
  have h13 : (2:ZMod 3929)^8838=3928 :=
    dense_square_append_digit (n:=4419) (bit:=0) h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*491)) 3929).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 3929)+2^8838=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_2_499 : 1997∣1+2^(18*499) := by
  have h0 : (2:ZMod 1997)^1=2 := by simp
  have h1 : (2:ZMod 1997)^2=4 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (2:ZMod 1997)^4=16 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (2:ZMod 1997)^8=256 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (2:ZMod 1997)^17=1267 :=
    dense_square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (2:ZMod 1997)^35=1399 :=
    dense_square_append_digit (n:=17) (bit:=1) h4 (by decide +kernel)
  have h6 : (2:ZMod 1997)^70=141 :=
    dense_square_append_digit (n:=35) (bit:=0) h5 (by decide +kernel)
  have h7 : (2:ZMod 1997)^140=1908 :=
    dense_square_append_digit (n:=70) (bit:=0) h6 (by decide +kernel)
  have h8 : (2:ZMod 1997)^280=1930 :=
    dense_square_append_digit (n:=140) (bit:=0) h7 (by decide +kernel)
  have h9 : (2:ZMod 1997)^561=990 :=
    dense_square_append_digit (n:=280) (bit:=1) h8 (by decide +kernel)
  have h10 : (2:ZMod 1997)^1122=1570 :=
    dense_square_append_digit (n:=561) (bit:=0) h9 (by decide +kernel)
  have h11 : (2:ZMod 1997)^2245=1204 :=
    dense_square_append_digit (n:=1122) (bit:=1) h10 (by decide +kernel)
  have h12 : (2:ZMod 1997)^4491=1585 :=
    dense_square_append_digit (n:=2245) (bit:=1) h11 (by decide +kernel)
  have h13 : (2:ZMod 1997)^8982=1996 :=
    dense_square_append_digit (n:=4491) (bit:=0) h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+2^(18*499)) 1997).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1997)+2^8982=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8600000 in
theorem dense_binary_exponent_sieve {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (seedResidue : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1) : ∀ d∈({11,19,29,53,83,89,113,131,149,157,167,173,179,197,211,227,229,233,239,241,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,373,379,383,389,397,401,409,419,421,431,433,439,449,457,461,463,467,479,487,491,499}:Finset ℕ), ¬d∣a := by
  obtain ⟨_,fromTwo,_,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have source {r d : ℕ} (w : r∣1+2^(18*d)) (coprime : Nat.Coprime 18 d) (odd : Odd d)
      (div : d∣a) : r∣2^a+1 := by
    have carried := w.trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=18*d)
      (dense_scaled_odd_level binary (by decide) coprime odd div))
    simpa only [Nat.add_comm 1 (2^a)] using carried
  intro d hd div
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have seed := source (d:=11) dense_witness_2_11 (by decide) (by decide) div
    have qp : Nat.Prime 397 := by norm_num
    have qpMem := fromTwo 397 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    exact Or.inl ⟨by decide,by decide +kernel⟩
  · have seed := source (d:=19) dense_witness_2_19 (by decide) (by decide) div
    have qp : Nat.Prime 229 := by norm_num
    have qpMem := fromTwo 229 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    exact Or.inl ⟨by decide,by decide +kernel⟩
  · have seed := source (d:=29) dense_witness_2_29 (by decide) (by decide) div
    have qp : Nat.Prime 349 := by norm_num
    have qpMem := fromTwo 349 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    exact Or.inl ⟨by decide,by decide +kernel⟩
  · have seed := source (d:=53) dense_witness_2_53 (by decide) (by decide) div
    have qp : Nat.Prime 10177 := by norm_num
    have qpMem := fromTwo 10177 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=83) dense_witness_2_83 (by decide) (by decide) div
    have qp : Nat.Prime 997 := by norm_num
    have qpMem := fromTwo 997 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨499,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inl ⟨by decide,by decide +kernel⟩
  · have seed := source (d:=89) dense_witness_2_89 (by decide) (by decide) div
    have qp : Nat.Prime 1069 := by norm_num
    have qpMem := fromTwo 1069 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨107,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=113) dense_witness_2_113 (by decide) (by decide) div
    have qp : Nat.Prime 2713 := by norm_num
    have qpMem := fromTwo 2713 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨23,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=131) dense_witness_2_131 (by decide) (by decide) div
    have qp : Nat.Prime 9433 := by norm_num
    have qpMem := fromTwo 9433 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨53,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=149) dense_witness_2_149 (by decide) (by decide) div
    have qp : Nat.Prime 1789 := by norm_num
    have qpMem := fromTwo 1789 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨179,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=157) dense_witness_2_157 (by decide) (by decide) div
    have qp : Nat.Prime 3769 := by norm_num
    have qpMem := fromTwo 3769 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨13,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inl (by decide)))
  · have seed := source (d:=167) dense_witness_2_167 (by decide) (by decide) div
    have qp : Nat.Prime 709417 := by norm_num
    have qpMem := fromTwo 709417 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨47,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=173) dense_witness_2_173 (by decide) (by decide) div
    have qp : Nat.Prime 6229 := by norm_num
    have qpMem := fromTwo 6229 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=179) dense_witness_2_179 (by decide) (by decide) div
    have qp : Nat.Prime 12889 := by norm_num
    have qpMem := fromTwo 12889 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨1289,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=197) dense_witness_2_197 (by decide) (by decide) div
    have qp : Nat.Prime 4729 := by norm_num
    have qpMem := fromTwo 4729 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨11,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨109,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=211) dense_witness_2_211 (by decide) (by decide) div
    have qp : Nat.Prime 53173 := by norm_num
    have qpMem := fromTwo 53173 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨11,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨109,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=227) dense_witness_2_227 (by decide) (by decide) div
    have qp : Nat.Prime 5449 := by norm_num
    have qpMem := fromTwo 5449 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨109,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inl (by decide)))
  · have seed := source (d:=229) dense_witness_2_229 (by decide) (by decide) div
    have qp : Nat.Prime 2749 := by norm_num
    have qpMem := fromTwo 2749 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨11,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨109,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=233) dense_witness_2_233 (by decide) (by decide) div
    have qp : Nat.Prime 8389 := by norm_num
    have qpMem := fromTwo 8389 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨839,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=239) dense_witness_2_239 (by decide) (by decide) div
    have qp : Nat.Prime 129061 := by norm_num
    have qpMem := fromTwo 129061 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨47,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=241) dense_witness_2_241 (by decide) (by decide) div
    have qp : Nat.Prime 26029 := by norm_num
    have qpMem := fromTwo 26029 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨19,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨37,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=263) dense_witness_2_263 (by decide) (by decide) div
    have qp : Nat.Prime 119929 := by norm_num
    have qpMem := fromTwo 119929 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨67,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inl ⟨by decide,by decide +kernel⟩
  · have seed := source (d:=269) dense_witness_2_269 (by decide) (by decide) div
    have qp : Nat.Prime 2153 := by norm_num
    exact (by decide : ¬(2153=5 ∨ 2153=41 ∨ 2153%12=1)) (seedResidue 2153 qp seed)
  · have seed := source (d:=271) dense_witness_2_271 (by decide) (by decide) div
    have qp : Nat.Prime 29269 := by norm_num
    have qpMem := fromTwo 29269 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨2927,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=277) dense_witness_2_277 (by decide) (by decide) div
    have qp : Nat.Prime 1109 := by norm_num
    exact (by decide : ¬(1109=5 ∨ 1109=41 ∨ 1109%12=1)) (seedResidue 1109 qp seed)
  · have seed := source (d:=281) dense_witness_2_281 (by decide) (by decide) div
    have qp : Nat.Prime 3373 := by norm_num
    have qpMem := fromTwo 3373 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=283) dense_witness_2_283 (by decide) (by decide) div
    have qp : Nat.Prime 346393 := by norm_num
    have qpMem := fromTwo 346393 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨31,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inl ⟨by decide,by decide +kernel⟩
  · have seed := source (d:=293) dense_witness_2_293 (by decide) (by decide) div
    have qp : Nat.Prime 5861 := by norm_num
    exact (by decide : ¬(5861=5 ∨ 5861=41 ∨ 5861%12=1)) (seedResidue 5861 qp seed)
  · have seed := source (d:=307) dense_witness_2_307 (by decide) (by decide) div
    have qp : Nat.Prime 1229 := by norm_num
    exact (by decide : ¬(1229=5 ∨ 1229=41 ∨ 1229%12=1)) (seedResidue 1229 qp seed)
  · have seed := source (d:=311) dense_witness_2_311 (by decide) (by decide) div
    have qp : Nat.Prime 6221 := by norm_num
    exact (by decide : ¬(6221=5 ∨ 6221=41 ∨ 6221%12=1)) (seedResidue 6221 qp seed)
  · have seed := source (d:=313) dense_witness_2_313 (by decide) (by decide) div
    have qp : Nat.Prime 42569 := by norm_num
    exact (by decide : ¬(42569=5 ∨ 42569=41 ∨ 42569%12=1)) (seedResidue 42569 qp seed)
  · have seed := source (d:=317) dense_witness_2_317 (by decide) (by decide) div
    have qp : Nat.Prime 15217 := by norm_num
    have qpMem := fromTwo 15217 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=331) dense_witness_2_331 (by decide) (by decide) div
    have qp : Nat.Prime 589181 := by norm_num
    exact (by decide : ¬(589181=5 ∨ 589181=41 ∨ 589181%12=1)) (seedResidue 589181 qp seed)
  · have seed := source (d:=337) dense_witness_2_337 (by decide) (by decide) div
    have qp : Nat.Prime 5393 := by norm_num
    exact (by decide : ¬(5393=5 ∨ 5393=41 ∨ 5393%12=1)) (seedResidue 5393 qp seed)
  · have seed := source (d:=347) dense_witness_2_347 (by decide) (by decide) div
    have qp : Nat.Prime 2777 := by norm_num
    exact (by decide : ¬(2777=5 ∨ 2777=41 ∨ 2777%12=1)) (seedResidue 2777 qp seed)
  · have seed := source (d:=349) dense_witness_2_349 (by decide) (by decide) div
    have qp : Nat.Prime 8377 := by norm_num
    have qpMem := fromTwo 8377 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨59,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=353) dense_witness_2_353 (by decide) (by decide) div
    have qp : Nat.Prime 76249 := by norm_num
    have qpMem := fromTwo 76249 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨61,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inl ⟨by decide,by decide +kernel⟩
  · have seed := source (d:=359) dense_witness_2_359 (by decide) (by decide) div
    have qp : Nat.Prime 64621 := by norm_num
    have qpMem := fromTwo 64621 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨79,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨157,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=373) dense_witness_2_373 (by decide) (by decide) div
    have qp : Nat.Prime 1493 := by norm_num
    exact (by decide : ¬(1493=5 ∨ 1493=41 ∨ 1493%12=1)) (seedResidue 1493 qp seed)
  · have seed := source (d:=379) dense_witness_2_379 (by decide) (by decide) div
    have qp : Nat.Prime 4549 := by norm_num
    have qpMem := fromTwo 4549 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=383) dense_witness_2_383 (by decide) (by decide) div
    have qp : Nat.Prime 4597 := by norm_num
    have qpMem := fromTwo 4597 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨11,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨109,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=389) dense_witness_2_389 (by decide) (by decide) div
    have qp : Nat.Prime 17117 := by norm_num
    exact (by decide : ¬(17117=5 ∨ 17117=41 ∨ 17117%12=1)) (seedResidue 17117 qp seed)
  · have seed := source (d:=397) dense_witness_2_397 (by decide) (by decide) div
    have qp : Nat.Prime 11117 := by norm_num
    exact (by decide : ¬(11117=5 ∨ 11117=41 ∨ 11117%12=1)) (seedResidue 11117 qp seed)
  · have seed := source (d:=401) dense_witness_2_401 (by decide) (by decide) div
    have qp : Nat.Prime 3209 := by norm_num
    exact (by decide : ¬(3209=5 ∨ 3209=41 ∨ 3209%12=1)) (seedResidue 3209 qp seed)
  · have seed := source (d:=409) dense_witness_2_409 (by decide) (by decide) div
    have qp : Nat.Prime 1637 := by norm_num
    exact (by decide : ¬(1637=5 ∨ 1637=41 ∨ 1637%12=1)) (seedResidue 1637 qp seed)
  · have seed := source (d:=419) dense_witness_2_419 (by decide) (by decide) div
    have qp : Nat.Prime 30169 := by norm_num
    have qpMem := fromTwo 30169 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=421) dense_witness_2_421 (by decide) (by decide) div
    have qp : Nat.Prime 30313 := by norm_num
    have qpMem := fromTwo 30313 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨23,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=431) dense_witness_2_431 (by decide) (by decide) div
    have qp : Nat.Prime 91373 := by norm_num
    exact (by decide : ¬(91373=5 ∨ 91373=41 ∨ 91373%12=1)) (seedResidue 91373 qp seed)
  · have seed := source (d:=433) dense_witness_2_433 (by decide) (by decide) div
    have qp : Nat.Prime 1733 := by norm_num
    exact (by decide : ¬(1733=5 ∨ 1733=41 ∨ 1733%12=1)) (seedResidue 1733 qp seed)
  · have seed := source (d:=439) dense_witness_2_439 (by decide) (by decide) div
    have qp : Nat.Prime 695377 := by norm_num
    have qpMem := fromTwo 695377 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨37,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inl (by decide)))
  · have seed := source (d:=449) dense_witness_2_449 (by decide) (by decide) div
    have qp : Nat.Prime 3593 := by norm_num
    exact (by decide : ¬(3593=5 ∨ 3593=41 ∨ 3593%12=1)) (seedResidue 3593 qp seed)
  · have seed := source (d:=457) dense_witness_2_457 (by decide) (by decide) div
    have qp : Nat.Prime 16453 := by norm_num
    have qpMem := fromTwo 16453 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨19,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨37,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=461) dense_witness_2_461 (by decide) (by decide) div
    have qp : Nat.Prime 14753 := by norm_num
    exact (by decide : ¬(14753=5 ∨ 14753=41 ∨ 14753%12=1)) (seedResidue 14753 qp seed)
  · have seed := source (d:=463) dense_witness_2_463 (by decide) (by decide) div
    have qp : Nat.Prime 5557 := by norm_num
    have qpMem := fromTwo 5557 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=467) dense_witness_2_467 (by decide) (by decide) div
    have qp : Nat.Prime 252181 := by norm_num
    have qpMem := fromTwo 252181 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=479) dense_witness_2_479 (by decide) (by decide) div
    have qp : Nat.Prime 5749 := by norm_num
    have qpMem := fromTwo 5749 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨23,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=487) dense_witness_2_487 (by decide) (by decide) div
    have qp : Nat.Prime 1949 := by norm_num
    exact (by decide : ¬(1949=5 ∨ 1949=41 ∨ 1949%12=1)) (seedResidue 1949 qp seed)
  · have seed := source (d:=491) dense_witness_2_491 (by decide) (by decide) div
    have qp : Nat.Prime 3929 := by norm_num
    exact (by decide : ¬(3929=5 ∨ 3929=41 ∨ 3929%12=1)) (seedResidue 3929 qp seed)
  · have seed := source (d:=499) dense_witness_2_499 (by decide) (by decide) div
    have qp : Nat.Prime 1997 := by norm_num
    exact (by decide : ¬(1997=5 ∨ 1997=41 ∨ 1997%12=1)) (seedResidue 1997 qp seed)

end Erdos1052.DenseSmallSupport
