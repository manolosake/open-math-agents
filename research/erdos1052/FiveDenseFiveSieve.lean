import research.erdos1052.FiveDenseSmallSupport

/-! Checked five seed witnesses for the dense support case. -/

namespace Erdos1052.DenseSmallSupport

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)


set_option maxRecDepth 12000 in
private theorem dense_witness_5_13 : 51169∣1+5^(4*13) := by
  have h0 : (5:ZMod 51169)^1=5 := by simp
  have h1 : (5:ZMod 51169)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 51169)^6=15625 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 51169)^13=15461 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 51169)^26=32122 :=
    dense_square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 51169)^52=51168 :=
    dense_square_append_digit (n:=26) (bit:=0) h4 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*13)) 51169).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 51169)+5^52=0
  rw [h5]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_17 : 137∣1+5^(4*17) := by
  have h0 : (5:ZMod 137)^1=5 := by simp
  have h1 : (5:ZMod 137)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 137)^4=77 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 137)^8=38 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 137)^17=96 :=
    dense_square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 137)^34=37 :=
    dense_square_append_digit (n:=17) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 137)^68=136 :=
    dense_square_append_digit (n:=34) (bit:=0) h5 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*17)) 137).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 137)+5^68=0
  rw [h6]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_19 : 457∣1+5^(4*19) := by
  have h0 : (5:ZMod 457)^1=5 := by simp
  have h1 : (5:ZMod 457)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 457)^4=168 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 457)^9=364 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 457)^19=287 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 457)^38=109 :=
    dense_square_append_digit (n:=19) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 457)^76=456 :=
    dense_square_append_digit (n:=38) (bit:=0) h5 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*19)) 457).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 457)+5^76=0
  rw [h6]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_29 : 233∣1+5^(4*29) := by
  have h0 : (5:ZMod 233)^1=5 := by simp
  have h1 : (5:ZMod 233)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 233)^7=70 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 233)^14=7 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 233)^29=12 :=
    dense_square_append_digit (n:=14) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 233)^58=144 :=
    dense_square_append_digit (n:=29) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 233)^116=232 :=
    dense_square_append_digit (n:=58) (bit:=0) h5 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*29)) 233).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 233)+5^116=0
  rw [h6]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_37 : 3257∣1+5^(4*37) := by
  have h0 : (5:ZMod 3257)^1=5 := by simp
  have h1 : (5:ZMod 3257)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 3257)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 3257)^9=2182 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 3257)^18=2647 :=
    dense_square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 3257)^37=753 :=
    dense_square_append_digit (n:=18) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 3257)^74=291 :=
    dense_square_append_digit (n:=37) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 3257)^148=3256 :=
    dense_square_append_digit (n:=74) (bit:=0) h6 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*37)) 3257).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 3257)+5^148=0
  rw [h7]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_41 : 2953∣1+5^(4*41) := by
  have h0 : (5:ZMod 2953)^1=5 := by simp
  have h1 : (5:ZMod 2953)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 2953)^5=172 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 2953)^10=54 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 2953)^20=2916 :=
    dense_square_append_digit (n:=10) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 2953)^41=939 :=
    dense_square_append_digit (n:=20) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 2953)^82=1727 :=
    dense_square_append_digit (n:=41) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 2953)^164=2952 :=
    dense_square_append_digit (n:=82) (bit:=0) h6 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*41)) 2953).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2953)+5^164=0
  rw [h7]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_43 : 18233∣1+5^(4*43) := by
  have h0 : (5:ZMod 18233)^1=5 := by simp
  have h1 : (5:ZMod 18233)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 18233)^5=3125 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 18233)^10=10970 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 18233)^21=15500 :=
    dense_square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 18233)^43=5261 :=
    dense_square_append_digit (n:=21) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 18233)^86=427 :=
    dense_square_append_digit (n:=43) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 18233)^172=18232 :=
    dense_square_append_digit (n:=86) (bit:=0) h6 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*43)) 18233).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 18233)+5^172=0
  rw [h7]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_47 : 90617∣1+5^(4*47) := by
  have h0 : (5:ZMod 90617)^1=5 := by simp
  have h1 : (5:ZMod 90617)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 90617)^5=3125 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 90617)^11=76179 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 90617)^23=2486 :=
    dense_square_append_digit (n:=11) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 90617)^47=583 :=
    dense_square_append_digit (n:=23) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 90617)^94=68038 :=
    dense_square_append_digit (n:=47) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 90617)^188=90616 :=
    dense_square_append_digit (n:=94) (bit:=0) h6 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*47)) 90617).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 90617)+5^188=0
  rw [h7]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_59 : 1889∣1+5^(4*59) := by
  have h0 : (5:ZMod 1889)^1=5 := by simp
  have h1 : (5:ZMod 1889)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 1889)^7=676 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 1889)^14=1727 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 1889)^29=879 :=
    dense_square_append_digit (n:=14) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 1889)^59=200 :=
    dense_square_append_digit (n:=29) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 1889)^118=331 :=
    dense_square_append_digit (n:=59) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 1889)^236=1888 :=
    dense_square_append_digit (n:=118) (bit:=0) h6 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*59)) 1889).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1889)+5^236=0
  rw [h7]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_103 : 875089∣1+5^(4*103) := by
  have h0 : (5:ZMod 875089)^1=5 := by simp
  have h1 : (5:ZMod 875089)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 875089)^6=15625 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 875089)^12=865883 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 875089)^25=209104 :=
    dense_square_append_digit (n:=12) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 875089)^51=679388 :=
    dense_square_append_digit (n:=25) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 875089)^103=431313 :=
    dense_square_append_digit (n:=51) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 875089)^206=108904 :=
    dense_square_append_digit (n:=103) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 875089)^412=875088 :=
    dense_square_append_digit (n:=206) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*103)) 875089).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 875089)+5^412=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_107 : 857∣1+5^(4*107) := by
  have h0 : (5:ZMod 857)^1=5 := by simp
  have h1 : (5:ZMod 857)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 857)^6=199 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 857)^13=38 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 857)^26=587 :=
    dense_square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 857)^53=275 :=
    dense_square_append_digit (n:=26) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 857)^107=188 :=
    dense_square_append_digit (n:=53) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 857)^214=207 :=
    dense_square_append_digit (n:=107) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 857)^428=856 :=
    dense_square_append_digit (n:=214) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*107)) 857).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 857)+5^428=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_109 : 464777∣1+5^(4*109) := by
  have h0 : (5:ZMod 464777)^1=5 := by simp
  have h1 : (5:ZMod 464777)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 464777)^6=15625 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 464777)^13=198723 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 464777)^27=152073 :=
    dense_square_append_digit (n:=13) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 464777)^54=288140 :=
    dense_square_append_digit (n:=27) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 464777)^109=284018 :=
    dense_square_append_digit (n:=54) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 464777)^218=457758 :=
    dense_square_append_digit (n:=109) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 464777)^436=464776 :=
    dense_square_append_digit (n:=218) (bit:=0) h7 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*109)) 464777).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 464777)+5^436=0
  rw [h8]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_137 : 1097∣1+5^(4*137) := by
  have h0 : (5:ZMod 1097)^1=5 := by simp
  have h1 : (5:ZMod 1097)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 1097)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 1097)^8=93 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 1097)^17=462 :=
    dense_square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 1097)^34=626 :=
    dense_square_append_digit (n:=17) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 1097)^68=247 :=
    dense_square_append_digit (n:=34) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 1097)^137=79 :=
    dense_square_append_digit (n:=68) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1097)^274=756 :=
    dense_square_append_digit (n:=137) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1097)^548=1096 :=
    dense_square_append_digit (n:=274) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*137)) 1097).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1097)+5^548=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_149 : 1193∣1+5^(4*149) := by
  have h0 : (5:ZMod 1193)^1=5 := by simp
  have h1 : (5:ZMod 1193)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 1193)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 1193)^9=184 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 1193)^18=452 :=
    dense_square_append_digit (n:=9) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 1193)^37=312 :=
    dense_square_append_digit (n:=18) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 1193)^74=711 :=
    dense_square_append_digit (n:=37) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 1193)^149=831 :=
    dense_square_append_digit (n:=74) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1193)^298=1007 :=
    dense_square_append_digit (n:=149) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1193)^596=1192 :=
    dense_square_append_digit (n:=298) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*149)) 1193).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1193)+5^596=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_173 : 13841∣1+5^(4*173) := by
  have h0 : (5:ZMod 13841)^1=5 := by simp
  have h1 : (5:ZMod 13841)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 13841)^5=3125 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 13841)^10=7720 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 13841)^21=9111 :=
    dense_square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 13841)^43=1538 :=
    dense_square_append_digit (n:=21) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 13841)^86=12474 :=
    dense_square_append_digit (n:=43) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 13841)^173=770 :=
    dense_square_append_digit (n:=86) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 13841)^346=11578 :=
    dense_square_append_digit (n:=173) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 13841)^692=13840 :=
    dense_square_append_digit (n:=346) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*173)) 13841).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 13841)+5^692=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_179 : 1433∣1+5^(4*179) := by
  have h0 : (5:ZMod 1433)^1=5 := by simp
  have h1 : (5:ZMod 1433)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 1433)^5=259 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 1433)^11=83 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 1433)^22=1157 :=
    dense_square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 1433)^44=227 :=
    dense_square_append_digit (n:=22) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 1433)^89=1138 :=
    dense_square_append_digit (n:=44) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 1433)^179=926 :=
    dense_square_append_digit (n:=89) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1433)^358=542 :=
    dense_square_append_digit (n:=179) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1433)^716=1432 :=
    dense_square_append_digit (n:=358) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*179)) 1433).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1433)+5^716=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_181 : 8689∣1+5^(4*181) := by
  have h0 : (5:ZMod 8689)^1=5 := by simp
  have h1 : (5:ZMod 8689)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 8689)^5=3125 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 8689)^11=4634 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 8689)^22=3437 :=
    dense_square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 8689)^45=5712 :=
    dense_square_append_digit (n:=22) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 8689)^90=8438 :=
    dense_square_append_digit (n:=45) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 8689)^181=2201 :=
    dense_square_append_digit (n:=90) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 8689)^362=4628 :=
    dense_square_append_digit (n:=181) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 8689)^724=8688 :=
    dense_square_append_digit (n:=362) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*181)) 8689).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 8689)+5^724=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_193 : 3089∣1+5^(4*193) := by
  have h0 : (5:ZMod 3089)^1=5 := by simp
  have h1 : (5:ZMod 3089)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 3089)^6=180 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 3089)^12=1510 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 3089)^24=418 :=
    dense_square_append_digit (n:=12) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 3089)^48=1740 :=
    dense_square_append_digit (n:=24) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 3089)^96=380 :=
    dense_square_append_digit (n:=48) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 3089)^193=2263 :=
    dense_square_append_digit (n:=96) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 3089)^386=2696 :=
    dense_square_append_digit (n:=193) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 3089)^772=3088 :=
    dense_square_append_digit (n:=386) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*193)) 3089).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 3089)+5^772=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_239 : 1913∣1+5^(4*239) := by
  have h0 : (5:ZMod 1913)^1=5 := by simp
  have h1 : (5:ZMod 1913)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 1913)^7=1605 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 1913)^14=1127 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 1913)^29=1398 :=
    dense_square_append_digit (n:=14) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 1913)^59=416 :=
    dense_square_append_digit (n:=29) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 1913)^119=604 :=
    dense_square_append_digit (n:=59) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 1913)^239=991 :=
    dense_square_append_digit (n:=119) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 1913)^478=712 :=
    dense_square_append_digit (n:=239) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 1913)^956=1912 :=
    dense_square_append_digit (n:=478) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*239)) 1913).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1913)+5^956=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_251 : 14057∣1+5^(4*251) := by
  have h0 : (5:ZMod 14057)^1=5 := by simp
  have h1 : (5:ZMod 14057)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 14057)^7=7840 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 14057)^15=13866 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 14057)^31=13721 :=
    dense_square_append_digit (n:=15) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 14057)^62=440 :=
    dense_square_append_digit (n:=31) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 14057)^125=12124 :=
    dense_square_append_digit (n:=62) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 14057)^251=692 :=
    dense_square_append_digit (n:=125) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 14057)^502=926 :=
    dense_square_append_digit (n:=251) (bit:=0) h7 (by decide +kernel)
  have h9 : (5:ZMod 14057)^1004=14056 :=
    dense_square_append_digit (n:=502) (bit:=0) h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*251)) 14057).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 14057)+5^1004=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_269 : 2153∣1+5^(4*269) := by
  have h0 : (5:ZMod 2153)^1=5 := by simp
  have h1 : (5:ZMod 2153)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 2153)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 2153)^8=932 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 2153)^16=965 :=
    dense_square_append_digit (n:=8) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 2153)^33=1339 :=
    dense_square_append_digit (n:=16) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 2153)^67=1666 :=
    dense_square_append_digit (n:=33) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 2153)^134=339 :=
    dense_square_append_digit (n:=67) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 2153)^269=1907 :=
    dense_square_append_digit (n:=134) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 2153)^538=232 :=
    dense_square_append_digit (n:=269) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 2153)^1076=2152 :=
    dense_square_append_digit (n:=538) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*269)) 2153).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2153)+5^1076=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_283 : 6793∣1+5^(4*283) := by
  have h0 : (5:ZMod 6793)^1=5 := by simp
  have h1 : (5:ZMod 6793)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 6793)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 6793)^8=3424 :=
    dense_square_append_digit (n:=4) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 6793)^17=2083 :=
    dense_square_append_digit (n:=8) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 6793)^35=4396 :=
    dense_square_append_digit (n:=17) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 6793)^70=5524 :=
    dense_square_append_digit (n:=35) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 6793)^141=2100 :=
    dense_square_append_digit (n:=70) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 6793)^283=6715 :=
    dense_square_append_digit (n:=141) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 6793)^566=6084 :=
    dense_square_append_digit (n:=283) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 6793)^1132=6792 :=
    dense_square_append_digit (n:=566) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*283)) 6793).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 6793)+5^1132=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_311 : 17417∣1+5^(4*311) := by
  have h0 : (5:ZMod 17417)^1=5 := by simp
  have h1 : (5:ZMod 17417)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 17417)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 17417)^9=2421 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 17417)^19=10811 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 17417)^38=9651 :=
    dense_square_append_digit (n:=19) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 17417)^77=13259 :=
    dense_square_append_digit (n:=38) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 17417)^155=4249 :=
    dense_square_append_digit (n:=77) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 17417)^311=15111 :=
    dense_square_append_digit (n:=155) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 17417)^622=5451 :=
    dense_square_append_digit (n:=311) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 17417)^1244=17416 :=
    dense_square_append_digit (n:=622) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*311)) 17417).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 17417)+5^1244=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_313 : 5009∣1+5^(4*313) := by
  have h0 : (5:ZMod 5009)^1=5 := by simp
  have h1 : (5:ZMod 5009)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 5009)^4=625 :=
    dense_square_append_digit (n:=2) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 5009)^9=4624 :=
    dense_square_append_digit (n:=4) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 5009)^19=4802 :=
    dense_square_append_digit (n:=9) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 5009)^39=3867 :=
    dense_square_append_digit (n:=19) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 5009)^78=1824 :=
    dense_square_append_digit (n:=39) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 5009)^156=1000 :=
    dense_square_append_digit (n:=78) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 5009)^313=1018 :=
    dense_square_append_digit (n:=156) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 5009)^626=4470 :=
    dense_square_append_digit (n:=313) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 5009)^1252=5008 :=
    dense_square_append_digit (n:=626) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*313)) 5009).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 5009)+5^1252=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_347 : 2777∣1+5^(4*347) := by
  have h0 : (5:ZMod 2777)^1=5 := by simp
  have h1 : (5:ZMod 2777)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 2777)^5=348 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 2777)^10=1693 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 2777)^21=1925 :=
    dense_square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 2777)^43=2758 :=
    dense_square_append_digit (n:=21) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 2777)^86=361 :=
    dense_square_append_digit (n:=43) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 2777)^173=1787 :=
    dense_square_append_digit (n:=86) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 2777)^347=1872 :=
    dense_square_append_digit (n:=173) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 2777)^694=2587 :=
    dense_square_append_digit (n:=347) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 2777)^1388=2776 :=
    dense_square_append_digit (n:=694) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*347)) 2777).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2777)+5^1388=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_349 : 39089∣1+5^(4*349) := by
  have h0 : (5:ZMod 39089)^1=5 := by simp
  have h1 : (5:ZMod 39089)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 39089)^5=3125 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 39089)^10=32464 :=
    dense_square_append_digit (n:=5) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 39089)^21=7479 :=
    dense_square_append_digit (n:=10) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 39089)^43=34499 :=
    dense_square_append_digit (n:=21) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 39089)^87=34734 :=
    dense_square_append_digit (n:=43) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 39089)^174=7860 :=
    dense_square_append_digit (n:=87) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 39089)^349=16722 :=
    dense_square_append_digit (n:=174) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 39089)^698=21667 :=
    dense_square_append_digit (n:=349) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 39089)^1396=39088 :=
    dense_square_append_digit (n:=698) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*349)) 39089).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 39089)+5^1396=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_359 : 347513∣1+5^(4*359) := by
  have h0 : (5:ZMod 347513)^1=5 := by simp
  have h1 : (5:ZMod 347513)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 347513)^5=3125 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 347513)^11=176305 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 347513)^22=152740 :=
    dense_square_append_digit (n:=11) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 347513)^44=264884 :=
    dense_square_append_digit (n:=22) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 347513)^89=166163 :=
    dense_square_append_digit (n:=44) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 347513)^179=131056 :=
    dense_square_append_digit (n:=89) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 347513)^359=268094 :=
    dense_square_append_digit (n:=179) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 347513)^718=16611 :=
    dense_square_append_digit (n:=359) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 347513)^1436=347512 :=
    dense_square_append_digit (n:=718) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*359)) 347513).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 347513)+5^1436=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_373 : 98473∣1+5^(4*373) := by
  have h0 : (5:ZMod 98473)^1=5 := by simp
  have h1 : (5:ZMod 98473)^2=25 :=
    dense_square_append_digit (n:=1) (bit:=0) h0 (by decide +kernel)
  have h2 : (5:ZMod 98473)^5=3125 :=
    dense_square_append_digit (n:=2) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 98473)^11=83990 :=
    dense_square_append_digit (n:=5) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 98473)^23=48995 :=
    dense_square_append_digit (n:=11) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 98473)^46=33704 :=
    dense_square_append_digit (n:=23) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 98473)^93=72386 :=
    dense_square_append_digit (n:=46) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 98473)^186=83139 :=
    dense_square_append_digit (n:=93) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 98473)^373=87106 :=
    dense_square_append_digit (n:=186) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 98473)^746=12113 :=
    dense_square_append_digit (n:=373) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 98473)^1492=98472 :=
    dense_square_append_digit (n:=746) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*373)) 98473).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 98473)+5^1492=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_397 : 63521∣1+5^(4*397) := by
  have h0 : (5:ZMod 63521)^1=5 := by simp
  have h1 : (5:ZMod 63521)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 63521)^6=15625 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 63521)^12=29422 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 63521)^24=53417 :=
    dense_square_append_digit (n:=12) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 63521)^49=62845 :=
    dense_square_append_digit (n:=24) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 63521)^99=61645 :=
    dense_square_append_digit (n:=49) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 63521)^198=25721 :=
    dense_square_append_digit (n:=99) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 63521)^397=56651 :=
    dense_square_append_digit (n:=198) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 63521)^794=797 :=
    dense_square_append_digit (n:=397) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 63521)^1588=63520 :=
    dense_square_append_digit (n:=794) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*397)) 63521).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 63521)+5^1588=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_401 : 51329∣1+5^(4*401) := by
  have h0 : (5:ZMod 51329)^1=5 := by simp
  have h1 : (5:ZMod 51329)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 51329)^6=15625 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 51329)^12=19901 :=
    dense_square_append_digit (n:=6) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 51329)^25=27514 :=
    dense_square_append_digit (n:=12) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 51329)^50=20104 :=
    dense_square_append_digit (n:=25) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 51329)^100=6270 :=
    dense_square_append_digit (n:=50) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 51329)^200=46215 :=
    dense_square_append_digit (n:=100) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 51329)^401=30017 :=
    dense_square_append_digit (n:=200) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 51329)^802=42352 :=
    dense_square_append_digit (n:=401) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 51329)^1604=51328 :=
    dense_square_append_digit (n:=802) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*401)) 51329).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 51329)+5^1604=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_419 : 170953∣1+5^(4*419) := by
  have h0 : (5:ZMod 170953)^1=5 := by simp
  have h1 : (5:ZMod 170953)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 170953)^6=15625 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 170953)^13=98705 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 170953)^26=65555 :=
    dense_square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 170953)^52=41511 :=
    dense_square_append_digit (n:=26) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 170953)^104=127834 :=
    dense_square_append_digit (n:=52) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 170953)^209=158571 :=
    dense_square_append_digit (n:=104) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 170953)^419=16368 :=
    dense_square_append_digit (n:=209) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 170953)^838=28073 :=
    dense_square_append_digit (n:=419) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 170953)^1676=170952 :=
    dense_square_append_digit (n:=838) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*419)) 170953).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 170953)+5^1676=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_431 : 31033∣1+5^(4*431) := by
  have h0 : (5:ZMod 31033)^1=5 := by simp
  have h1 : (5:ZMod 31033)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 31033)^6=15625 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 31033)^13=20070 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 31033)^26=27593 :=
    dense_square_append_digit (n:=13) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 31033)^53=19102 :=
    dense_square_append_digit (n:=26) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 31033)^107=1950 :=
    dense_square_append_digit (n:=53) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 31033)^215=20304 :=
    dense_square_append_digit (n:=107) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 31033)^431=19187 :=
    dense_square_append_digit (n:=215) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 31033)^862=27523 :=
    dense_square_append_digit (n:=431) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 31033)^1724=31032 :=
    dense_square_append_digit (n:=862) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*431)) 31033).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 31033)+5^1724=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_433 : 218233∣1+5^(4*433) := by
  have h0 : (5:ZMod 218233)^1=5 := by simp
  have h1 : (5:ZMod 218233)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 218233)^6=15625 :=
    dense_square_append_digit (n:=3) (bit:=0) h1 (by decide +kernel)
  have h3 : (5:ZMod 218233)^13=125956 :=
    dense_square_append_digit (n:=6) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 218233)^27=147675 :=
    dense_square_append_digit (n:=13) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 218233)^54=100168 :=
    dense_square_append_digit (n:=27) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 218233)^108=147816 :=
    dense_square_append_digit (n:=54) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 218233)^216=81896 :=
    dense_square_append_digit (n:=108) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 218233)^433=135 :=
    dense_square_append_digit (n:=216) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 218233)^866=18225 :=
    dense_square_append_digit (n:=433) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 218233)^1732=218232 :=
    dense_square_append_digit (n:=866) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*433)) 218233).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 218233)+5^1732=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_449 : 3593∣1+5^(4*449) := by
  have h0 : (5:ZMod 3593)^1=5 := by simp
  have h1 : (5:ZMod 3593)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 3593)^7=2672 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 3593)^14=293 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 3593)^28=3210 :=
    dense_square_append_digit (n:=14) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 3593)^56=2969 :=
    dense_square_append_digit (n:=28) (bit:=0) h4 (by decide +kernel)
  have h6 : (5:ZMod 3593)^112=1332 :=
    dense_square_append_digit (n:=56) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 3593)^224=2875 :=
    dense_square_append_digit (n:=112) (bit:=0) h6 (by decide +kernel)
  have h8 : (5:ZMod 3593)^449=1439 :=
    dense_square_append_digit (n:=224) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 3593)^898=1153 :=
    dense_square_append_digit (n:=449) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 3593)^1796=3592 :=
    dense_square_append_digit (n:=898) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*449)) 3593).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 3593)+5^1796=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_479 : 3833∣1+5^(4*479) := by
  have h0 : (5:ZMod 3833)^1=5 := by simp
  have h1 : (5:ZMod 3833)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 3833)^7=1465 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 3833)^14=3578 :=
    dense_square_append_digit (n:=7) (bit:=0) h2 (by decide +kernel)
  have h4 : (5:ZMod 3833)^29=3153 :=
    dense_square_append_digit (n:=14) (bit:=1) h3 (by decide +kernel)
  have h5 : (5:ZMod 3833)^59=701 :=
    dense_square_append_digit (n:=29) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 3833)^119=52 :=
    dense_square_append_digit (n:=59) (bit:=1) h5 (by decide +kernel)
  have h7 : (5:ZMod 3833)^239=2021 :=
    dense_square_append_digit (n:=119) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 3833)^479=3814 :=
    dense_square_append_digit (n:=239) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 3833)^958=361 :=
    dense_square_append_digit (n:=479) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 3833)^1916=3832 :=
    dense_square_append_digit (n:=958) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*479)) 3833).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 3833)+5^1916=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem dense_witness_5_491 : 310313∣1+5^(4*491) := by
  have h0 : (5:ZMod 310313)^1=5 := by simp
  have h1 : (5:ZMod 310313)^3=125 :=
    dense_square_append_digit (n:=1) (bit:=1) h0 (by decide +kernel)
  have h2 : (5:ZMod 310313)^7=78125 :=
    dense_square_append_digit (n:=3) (bit:=1) h1 (by decide +kernel)
  have h3 : (5:ZMod 310313)^15=156453 :=
    dense_square_append_digit (n:=7) (bit:=1) h2 (by decide +kernel)
  have h4 : (5:ZMod 310313)^30=51769 :=
    dense_square_append_digit (n:=15) (bit:=0) h3 (by decide +kernel)
  have h5 : (5:ZMod 310313)^61=210839 :=
    dense_square_append_digit (n:=30) (bit:=1) h4 (by decide +kernel)
  have h6 : (5:ZMod 310313)^122=126045 :=
    dense_square_append_digit (n:=61) (bit:=0) h5 (by decide +kernel)
  have h7 : (5:ZMod 310313)^245=305881 :=
    dense_square_append_digit (n:=122) (bit:=1) h6 (by decide +kernel)
  have h8 : (5:ZMod 310313)^491=154212 :=
    dense_square_append_digit (n:=245) (bit:=1) h7 (by decide +kernel)
  have h9 : (5:ZMod 310313)^982=193876 :=
    dense_square_append_digit (n:=491) (bit:=0) h8 (by decide +kernel)
  have h10 : (5:ZMod 310313)^1964=310312 :=
    dense_square_append_digit (n:=982) (bit:=0) h9 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(4*491)) 310313).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 310313)+5^1964=0
  rw [h10]
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8600000 in
theorem dense_five_exponent_sieve {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (seedResidue : ∀ p, p.Prime → p≠2 → p∣1+5^e → p%24=1) : ∀ d∈({13,17,19,29,37,41,43,47,59,103,107,109,137,149,173,179,181,193,239,251,269,283,311,313,347,349,359,373,397,401,419,431,433,449,479,491}:Finset ℕ), ¬d∣e := by
  obtain ⟨_,_,_,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have source {r d : ℕ} (w : r∣1+5^(4*d)) (coprime : Nat.Coprime 4 d) (odd : Odd d)
      (div : d∣e) : r∣1+5^e := by
    have carried := w.trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4*d)
      (dense_scaled_odd_level five (by decide) coprime odd div))
    exact carried
  intro d hd div
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have seed := source (d:=13) dense_witness_5_13 (by decide) (by decide) div
    have qp : Nat.Prime 51169 := by norm_num
    have qpMem := fromFive 51169 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=17) dense_witness_5_17 (by decide) (by decide) div
    have qp : Nat.Prime 137 := by norm_num
    exact (by decide : 137%24≠1) (seedResidue 137 qp (by decide) seed)
  · have seed := source (d:=19) dense_witness_5_19 (by decide) (by decide) div
    have qp : Nat.Prime 457 := by norm_num
    have qpMem := fromFive 457 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    exact Or.inl ⟨by decide,by decide +kernel⟩
  · have seed := source (d:=29) dense_witness_5_29 (by decide) (by decide) div
    have qp : Nat.Prime 233 := by norm_num
    exact (by decide : 233%24≠1) (seedResidue 233 qp (by decide) seed)
  · have seed := source (d:=37) dense_witness_5_37 (by decide) (by decide) div
    have qp : Nat.Prime 3257 := by norm_num
    exact (by decide : 3257%24≠1) (seedResidue 3257 qp (by decide) seed)
  · have seed := source (d:=41) dense_witness_5_41 (by decide) (by decide) div
    have qp : Nat.Prime 2953 := by norm_num
    have qpMem := fromFive 2953 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=43) dense_witness_5_43 (by decide) (by decide) div
    have qp : Nat.Prime 18233 := by norm_num
    exact (by decide : 18233%24≠1) (seedResidue 18233 qp (by decide) seed)
  · have seed := source (d:=47) dense_witness_5_47 (by decide) (by decide) div
    have qp : Nat.Prime 90617 := by norm_num
    exact (by decide : 90617%24≠1) (seedResidue 90617 qp (by decide) seed)
  · have seed := source (d:=59) dense_witness_5_59 (by decide) (by decide) div
    have qp : Nat.Prime 1889 := by norm_num
    exact (by decide : 1889%24≠1) (seedResidue 1889 qp (by decide) seed)
  · have seed := source (d:=103) dense_witness_5_103 (by decide) (by decide) div
    have qp : Nat.Prime 875089 := by norm_num
    have qpMem := fromFive 875089 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨87509,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=107) dense_witness_5_107 (by decide) (by decide) div
    have qp : Nat.Prime 857 := by norm_num
    exact (by decide : 857%24≠1) (seedResidue 857 qp (by decide) seed)
  · have seed := source (d:=109) dense_witness_5_109 (by decide) (by decide) div
    have qp : Nat.Prime 464777 := by norm_num
    exact (by decide : 464777%24≠1) (seedResidue 464777 qp (by decide) seed)
  · have seed := source (d:=137) dense_witness_5_137 (by decide) (by decide) div
    have qp : Nat.Prime 1097 := by norm_num
    exact (by decide : 1097%24≠1) (seedResidue 1097 qp (by decide) seed)
  · have seed := source (d:=149) dense_witness_5_149 (by decide) (by decide) div
    have qp : Nat.Prime 1193 := by norm_num
    exact (by decide : 1193%24≠1) (seedResidue 1193 qp (by decide) seed)
  · have seed := source (d:=173) dense_witness_5_173 (by decide) (by decide) div
    have qp : Nat.Prime 13841 := by norm_num
    exact (by decide : 13841%24≠1) (seedResidue 13841 qp (by decide) seed)
  · have seed := source (d:=179) dense_witness_5_179 (by decide) (by decide) div
    have qp : Nat.Prime 1433 := by norm_num
    exact (by decide : 1433%24≠1) (seedResidue 1433 qp (by decide) seed)
  · have seed := source (d:=181) dense_witness_5_181 (by decide) (by decide) div
    have qp : Nat.Prime 8689 := by norm_num
    have qpMem := fromFive 8689 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨11,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨109,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=193) dense_witness_5_193 (by decide) (by decide) div
    have qp : Nat.Prime 3089 := by norm_num
    exact (by decide : 3089%24≠1) (seedResidue 3089 qp (by decide) seed)
  · have seed := source (d:=239) dense_witness_5_239 (by decide) (by decide) div
    have qp : Nat.Prime 1913 := by norm_num
    exact (by decide : 1913%24≠1) (seedResidue 1913 qp (by decide) seed)
  · have seed := source (d:=251) dense_witness_5_251 (by decide) (by decide) div
    have qp : Nat.Prime 14057 := by norm_num
    exact (by decide : 14057%24≠1) (seedResidue 14057 qp (by decide) seed)
  · have seed := source (d:=269) dense_witness_5_269 (by decide) (by decide) div
    have qp : Nat.Prime 2153 := by norm_num
    exact (by decide : 2153%24≠1) (seedResidue 2153 qp (by decide) seed)
  · have seed := source (d:=283) dense_witness_5_283 (by decide) (by decide) div
    have qp : Nat.Prime 6793 := by norm_num
    have qpMem := fromFive 6793 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨43,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inl ⟨by decide,by decide +kernel⟩
  · have seed := source (d:=311) dense_witness_5_311 (by decide) (by decide) div
    have qp : Nat.Prime 17417 := by norm_num
    exact (by decide : 17417%24≠1) (seedResidue 17417 qp (by decide) seed)
  · have seed := source (d:=313) dense_witness_5_313 (by decide) (by decide) div
    have qp : Nat.Prime 5009 := by norm_num
    exact (by decide : 5009%24≠1) (seedResidue 5009 qp (by decide) seed)
  · have seed := source (d:=347) dense_witness_5_347 (by decide) (by decide) div
    have qp : Nat.Prime 2777 := by norm_num
    exact (by decide : 2777%24≠1) (seedResidue 2777 qp (by decide) seed)
  · have seed := source (d:=349) dense_witness_5_349 (by decide) (by decide) div
    have qp : Nat.Prime 39089 := by norm_num
    exact (by decide : 39089%24≠1) (seedResidue 39089 qp (by decide) seed)
  · have seed := source (d:=359) dense_witness_5_359 (by decide) (by decide) div
    have qp : Nat.Prime 347513 := by norm_num
    exact (by decide : 347513%24≠1) (seedResidue 347513 qp (by decide) seed)
  · have seed := source (d:=373) dense_witness_5_373 (by decide) (by decide) div
    have qp : Nat.Prime 98473 := by norm_num
    have qpMem := fromFive 98473 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨53,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=397) dense_witness_5_397 (by decide) (by decide) div
    have qp : Nat.Prime 63521 := by norm_num
    exact (by decide : 63521%24≠1) (seedResidue 63521 qp (by decide) seed)
  · have seed := source (d:=401) dense_witness_5_401 (by decide) (by decide) div
    have qp : Nat.Prime 51329 := by norm_num
    exact (by decide : 51329%24≠1) (seedResidue 51329 qp (by decide) seed)
  · have seed := source (d:=419) dense_witness_5_419 (by decide) (by decide) div
    have qp : Nat.Prime 170953 := by norm_num
    have qpMem := fromFive 170953 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨7,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨13,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=431) dense_witness_5_431 (by decide) (by decide) div
    have qp : Nat.Prime 31033 := by norm_num
    have qpMem := fromFive 31033 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨59,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inl ⟨by decide,by decide⟩)
  · have seed := source (d:=433) dense_witness_5_433 (by decide) (by decide) div
    have qp : Nat.Prime 218233 := by norm_num
    have qpMem := fromFive 218233 qp (by decide) (by decide) seed
    apply dense_forbidden_support prime balance cutoff binary five qpMem
    refine Or.inr ⟨19,by norm_num,by decide,by decide,by decide,?_⟩
    exact Or.inr (Or.inr (Or.inr ⟨37,by decide +kernel,by decide,by decide⟩))
  · have seed := source (d:=449) dense_witness_5_449 (by decide) (by decide) div
    have qp : Nat.Prime 3593 := by norm_num
    exact (by decide : 3593%24≠1) (seedResidue 3593 qp (by decide) seed)
  · have seed := source (d:=479) dense_witness_5_479 (by decide) (by decide) div
    have qp : Nat.Prime 3833 := by norm_num
    exact (by decide : 3833%24≠1) (seedResidue 3833 qp (by decide) seed)
  · have seed := source (d:=491) dense_witness_5_491 (by decide) (by decide) div
    have qp : Nat.Prime 310313 := by norm_num
    exact (by decide : 310313%24≠1) (seedResidue 310313 qp (by decide) seed)

end Erdos1052.DenseSmallSupport
