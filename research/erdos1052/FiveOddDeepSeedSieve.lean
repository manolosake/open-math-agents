import research.erdos1052.FiveOddSupplierEdges

/-!
# Ten excluded valuations of the five-power exponent in the odd branch

The modular certificates check divisor witnesses by repeated squaring.
Each witness either contributes a forbidden prime congruent to two modulo
three or forces a second contributor at 7 or 13.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem square_seed_residue {p j : ℕ} {v w : ZMod p}
    (previous : (5:ZMod p)^(2^j)=v) (square : v^2=w) :
    (5:ZMod p)^(2^(j+1))=w := by
  rw [pow_succ,pow_mul,previous,square]

set_option maxRecDepth 12000 in
private theorem five_witness_9 : 19457 ∣ 1+5^(2^9) := by
  have h0 : (5:ZMod 19457)^(2^0)=5 := by simp
  have h1 : (5:ZMod 19457)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 19457)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 19457)^(2^3)=1485 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 19457)^(2^4)=6584 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 19457)^(2^5)=18317 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 19457)^(2^6)=15438 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 19457)^(2^7)=3051 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 19457)^(2^8)=8155 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 19457)^(2^9)=19456 :=
    square_seed_residue h8 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^9)) 19457).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 19457)+5^(2^9)=0
  rw [h9]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem five_witness_11 : 1503233 ∣ 1+5^(2^11) := by
  have h0 : (5:ZMod 1503233)^(2^0)=5 := by simp
  have h1 : (5:ZMod 1503233)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 1503233)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 1503233)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 1503233)^(2^4)=721727 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 1503233)^(2^5)=86000 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 1503233)^(2^6)=93640 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 1503233)^(2^7)=91511 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 1503233)^(2^8)=1255311 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 1503233)^(2^9)=1127180 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 1503233)^(2^10)=717567 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 1503233)^(2^11)=1503232 :=
    square_seed_residue h10 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^11)) 1503233).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 1503233)+5^(2^11)=0
  rw [h11]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem five_witness_13 : 163841 ∣ 1+5^(2^13) := by
  have h0 : (5:ZMod 163841)^(2^0)=5 := by simp
  have h1 : (5:ZMod 163841)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 163841)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 163841)^(2^3)=62943 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 163841)^(2^4)=145869 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 163841)^(2^5)=62173 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 163841)^(2^6)=145057 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 163841)^(2^7)=88983 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 163841)^(2^8)=30282 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 163841)^(2^9)=145288 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 163841)^(2^10)=147709 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 163841)^(2^11)=61916 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 163841)^(2^12)=39338 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 163841)^(2^13)=163840 :=
    square_seed_residue h12 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^13)) 163841).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 163841)+5^(2^13)=0
  rw [h13]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem five_witness_15 : 65537 ∣ 1+5^(2^15) := by
  have h0 : (5:ZMod 65537)^(2^0)=5 := by simp
  have h1 : (5:ZMod 65537)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 65537)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 65537)^(2^3)=62940 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 65537)^(2^4)=59635 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 65537)^(2^5)=33457 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 65537)^(2^6)=64426 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 65537)^(2^7)=54655 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 65537)^(2^8)=58102 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 65537)^(2^9)=31534 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 65537)^(2^10)=255 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 65537)^(2^11)=65025 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 65537)^(2^12)=65533 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 65537)^(2^13)=16 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 65537)^(2^14)=256 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 65537)^(2^15)=65536 :=
    square_seed_residue h14 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^15)) 65537).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 65537)+5^(2^15)=0
  rw [h15]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem five_witness_16 : 39714817 ∣ 1+5^(2^16) := by
  have h0 : (5:ZMod 39714817)^(2^0)=5 := by simp
  have h1 : (5:ZMod 39714817)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 39714817)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 39714817)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 39714817)^(2^4)=3563711 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 39714817)^(2^5)=31911261 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 39714817)^(2^6)=2757513 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 39714817)^(2^7)=39367532 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 39714817)^(2^8)=32686813 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 39714817)^(2^9)=38613737 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 39714817)^(2^10)=2947841 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 39714817)^(2^11)=5742413 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 39714817)^(2^12)=15077835 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 39714817)^(2^13)=32456262 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 39714817)^(2^14)=31015034 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 39714817)^(2^15)=29467875 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 39714817)^(2^16)=39714816 :=
    square_seed_residue h15 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^16)) 39714817).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 39714817)+5^(2^16)=0
  rw [h16]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem five_witness_17 : 786433 ∣ 1+5^(2^17) := by
  have h0 : (5:ZMod 786433)^(2^0)=5 := by simp
  have h1 : (5:ZMod 786433)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 786433)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 786433)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 786433)^(2^4)=227800 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 786433)^(2^5)=58495 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 786433)^(2^6)=681475 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 786433)^(2^7)=614733 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 786433)^(2^8)=662562 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 786433)^(2^9)=716811 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 786433)^(2^10)=436305 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 786433)^(2^11)=440344 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 786433)^(2^12)=704289 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 786433)^(2^13)=41596 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 786433)^(2^14)=74616 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 786433)^(2^15)=388249 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 786433)^(2^16)=100025 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 786433)^(2^17)=786432 :=
    square_seed_residue h16 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^17)) 786433).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 786433)+5^(2^17)=0
  rw [h17]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem five_witness_18 : 14155777 ∣ 1+5^(2^18) := by
  have h0 : (5:ZMod 14155777)^(2^0)=5 := by simp
  have h1 : (5:ZMod 14155777)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 14155777)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 14155777)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 14155777)^(2^4)=2770342 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 14155777)^(2^5)=13803982 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 14155777)^(2^6)=9919491 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 14155777)^(2^7)=5380053 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 14155777)^(2^8)=1885167 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 14155777)^(2^9)=4334708 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 14155777)^(2^10)=8688537 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 14155777)^(2^11)=11514365 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 14155777)^(2^12)=453315 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 14155777)^(2^13)=9230293 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 14155777)^(2^14)=9675001 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 14155777)^(2^15)=2706421 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 14155777)^(2^16)=6001469 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 14155777)^(2^17)=10897809 :=
    square_seed_residue h16 (by decide +kernel)
  have h18 : (5:ZMod 14155777)^(2^18)=14155776 :=
    square_seed_residue h17 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^18)) 14155777).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 14155777)+5^(2^18)=0
  rw [h18]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem five_witness_19 : 7340033 ∣ 1+5^(2^19) := by
  have h0 : (5:ZMod 7340033)^(2^0)=5 := by simp
  have h1 : (5:ZMod 7340033)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 7340033)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 7340033)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 7340033)^(2^4)=3284621 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 7340033)^(2^5)=2288657 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 7340033)^(2^6)=554387 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 7340033)^(2^7)=3083993 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 7340033)^(2^8)=3583573 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 7340033)^(2^9)=5830123 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 7340033)^(2^10)=6618267 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 7340033)^(2^11)=1996647 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 7340033)^(2^12)=7119319 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 7340033)^(2^13)=6210808 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 7340033)^(2^14)=1867700 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 7340033)^(2^15)=3986981 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 7340033)^(2^16)=1627581 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 7340033)^(2^17)=2001861 :=
    square_seed_residue h16 (by decide +kernel)
  have h18 : (5:ZMod 7340033)^(2^18)=2306278 :=
    square_seed_residue h17 (by decide +kernel)
  have h19 : (5:ZMod 7340033)^(2^19)=7340032 :=
    square_seed_residue h18 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^19)) 7340033).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 7340033)+5^(2^19)=0
  rw [h19]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem five_witness_23 : 167772161 ∣ 1+5^(2^23) := by
  have h0 : (5:ZMod 167772161)^(2^0)=5 := by simp
  have h1 : (5:ZMod 167772161)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 167772161)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 167772161)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 167772161)^(2^4)=82996276 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 167772161)^(2^5)=161049582 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 167772161)^(2^6)=113630510 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 167772161)^(2^7)=156114903 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 167772161)^(2^8)=72428267 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 167772161)^(2^9)=67819564 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 167772161)^(2^10)=5764420 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 167772161)^(2^11)=87045223 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 167772161)^(2^12)=44623020 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 167772161)^(2^13)=122534401 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 167772161)^(2^14)=141156419 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 167772161)^(2^15)=72819545 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 167772161)^(2^16)=24981033 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 167772161)^(2^17)=136577210 :=
    square_seed_residue h16 (by decide +kernel)
  have h18 : (5:ZMod 167772161)^(2^18)=128975965 :=
    square_seed_residue h17 (by decide +kernel)
  have h19 : (5:ZMod 167772161)^(2^19)=34217134 :=
    square_seed_residue h18 (by decide +kernel)
  have h20 : (5:ZMod 167772161)^(2^20)=140773932 :=
    square_seed_residue h19 (by decide +kernel)
  have h21 : (5:ZMod 167772161)^(2^21)=96278553 :=
    square_seed_residue h20 (by decide +kernel)
  have h22 : (5:ZMod 167772161)^(2^22)=65249968 :=
    square_seed_residue h21 (by decide +kernel)
  have h23 : (5:ZMod 167772161)^(2^23)=167772160 :=
    square_seed_residue h22 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^23)) 167772161).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 167772161)+5^(2^23)=0
  rw [h23]
  decide +kernel

set_option maxRecDepth 12000 in
private theorem five_witness_24 : 2483027969 ∣ 1+5^(2^24) := by
  have h0 : (5:ZMod 2483027969)^(2^0)=5 := by simp
  have h1 : (5:ZMod 2483027969)^(2^1)=25 :=
    square_seed_residue h0 (by decide +kernel)
  have h2 : (5:ZMod 2483027969)^(2^2)=625 :=
    square_seed_residue h1 (by decide +kernel)
  have h3 : (5:ZMod 2483027969)^(2^3)=390625 :=
    square_seed_residue h2 (by decide +kernel)
  have h4 : (5:ZMod 2483027969)^(2^4)=1123184516 :=
    square_seed_residue h3 (by decide +kernel)
  have h5 : (5:ZMod 2483027969)^(2^5)=735789337 :=
    square_seed_residue h4 (by decide +kernel)
  have h6 : (5:ZMod 2483027969)^(2^6)=508871394 :=
    square_seed_residue h5 (by decide +kernel)
  have h7 : (5:ZMod 2483027969)^(2^7)=309592166 :=
    square_seed_residue h6 (by decide +kernel)
  have h8 : (5:ZMod 2483027969)^(2^8)=1243817874 :=
    square_seed_residue h7 (by decide +kernel)
  have h9 : (5:ZMod 2483027969)^(2^9)=1055301465 :=
    square_seed_residue h8 (by decide +kernel)
  have h10 : (5:ZMod 2483027969)^(2^10)=1080031083 :=
    square_seed_residue h9 (by decide +kernel)
  have h11 : (5:ZMod 2483027969)^(2^11)=1888055276 :=
    square_seed_residue h10 (by decide +kernel)
  have h12 : (5:ZMod 2483027969)^(2^12)=435438537 :=
    square_seed_residue h11 (by decide +kernel)
  have h13 : (5:ZMod 2483027969)^(2^13)=2257430097 :=
    square_seed_residue h12 (by decide +kernel)
  have h14 : (5:ZMod 2483027969)^(2^14)=1525880563 :=
    square_seed_residue h13 (by decide +kernel)
  have h15 : (5:ZMod 2483027969)^(2^15)=595371400 :=
    square_seed_residue h14 (by decide +kernel)
  have h16 : (5:ZMod 2483027969)^(2^16)=440815535 :=
    square_seed_residue h15 (by decide +kernel)
  have h17 : (5:ZMod 2483027969)^(2^17)=1071077352 :=
    square_seed_residue h16 (by decide +kernel)
  have h18 : (5:ZMod 2483027969)^(2^18)=1314236313 :=
    square_seed_residue h17 (by decide +kernel)
  have h19 : (5:ZMod 2483027969)^(2^19)=2212286983 :=
    square_seed_residue h18 (by decide +kernel)
  have h20 : (5:ZMod 2483027969)^(2^20)=2430297338 :=
    square_seed_residue h19 (by decide +kernel)
  have h21 : (5:ZMod 2483027969)^(2^21)=2378720240 :=
    square_seed_residue h20 (by decide +kernel)
  have h22 : (5:ZMod 2483027969)^(2^22)=170908869 :=
    square_seed_residue h21 (by decide +kernel)
  have h23 : (5:ZMod 2483027969)^(2^23)=2047192899 :=
    square_seed_residue h22 (by decide +kernel)
  have h24 : (5:ZMod 2483027969)^(2^24)=2483027968 :=
    square_seed_residue h23 (by decide +kernel)
  apply (ZMod.natCast_eq_zero_iff (1+5^(2^24)) 2483027969).mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  change (1:ZMod 2483027969)+5^(2^24)=0
  rw [h24]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem five_odd_deep_excluded_valuations {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p ∈ P, p%3≠2)
    (h13 : 13∈P) (h103 : 103∈P) :
    ∀ j ∈ ({9,11,13,15,16,17,18,19,23,24} : Finset ℕ), e%(2*2^j) ≠ 2^j := by
  obtain ⟨close,_,unique,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have source {r j : ℕ} (witness : r∣1+5^(2^j)) (exp : e%(2*2^j)=2^j) : r∣1+5^e :=
    witness.trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2^j) exp)
  have badMod {r : ℕ} (odd : ¬2∣r) (five : ¬5∣r) (mod3 : r%3=2) (seed : r∣1+5^e) : False := by
    obtain ⟨c,cp,cd,c3⟩ := exists_prime_mod3 r mod3
    have c2 : c≠2 := fun h => odd (h ▸ cd)
    have c5 : c∉({5}:Finset ℕ) := fun h => five (Finset.mem_singleton.mp h ▸ cd)
    exact no2mod3 c (fromFive c cp c2 c5 (cd.trans seed)) c3
  have occupied {r c t : ℕ} (rp : r.Prime) (r2 : r≠2) (r5 : r∉({5}:Finset ℕ))
      (cp : c.Prime) (c2 : c≠2) (c5 : c∉({5}:Finset ℕ))
      (ht : t∈P) (old : c∣t+1) (new : c∣r+1) (diff : r≠t) (seed : r∣1+5^e) : False :=
    diff (unique c cp c2 c5 r (fromFive r rp r2 r5 seed) t ht new old)
  intro j member exp
  simp only [Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_9 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_11 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_13 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_15 exp)
  · exact occupied (r:=39714817) (c:=13) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) h103 (by decide) (by decide) (by decide)
      (source five_witness_16 exp)
  · have mem := fromFive 786433 (by norm_num) (by decide) (by decide) (source five_witness_17 exp)
    exact no2mod3 11 (close 11 (by decide) (by decide) (by decide) 786433 mem (by decide)) (by decide)
  · exact occupied (r:=14155777) (c:=7) (by norm_num) (by decide) (by decide)
      (by decide) (by decide) (by decide) h13 (by decide) (by decide) (by decide)
      (source five_witness_18 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_19 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_23 exp)
  · exact badMod (by decide) (by decide) (by decide) (source five_witness_24 exp)

end Erdos1052.ForcedCore
