import research.erdos1052.PowerfulCofactor
import research.erdos1052.FermatTrillionTree

/-!
# Two possible cores through one trillion for exponents congruent to 32 modulo 64

The unconditional path divisors restrict the core to a multiple of one of
nine divisors in this interval. For each such divisor, the powerful cofactor
decomposition and checked cutoffs enumerate every possible remaining square
and cube. Each resulting core is either explicitly named or has a checked
certificate of impossibility uniform over the entire exponent class.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000


private def activeDivisors : List ℕ := [151875, 7155625, 29597643, 256800625, 1394499649, 50045716681, 112239070441, 189411346323, 757618248267]

private def profile : ℕ → List ℕ
  | 151875 => [3, 3, 3, 3, 3, 5, 5, 5, 5]
  | 7155625 => [5, 5, 5, 5, 107, 107]
  | 29597643 => [3, 3, 3, 3, 3, 349, 349]
  | 256800625 => [5, 5, 5, 5, 641, 641]
  | 1394499649 => [107, 107, 349, 349]
  | 50045716681 => [349, 349, 641, 641]
  | 112239070441 => [335021, 335021]
  | 189411346323 => [3, 3, 3, 3, 3, 27919, 27919]
  | 757618248267 => [3, 3, 3, 3, 3, 55837, 55837]
  | _ => []

private def bases : List ℕ :=
  [151875, 455625, 759375, 2278125, 7155625, 29597643, 35778125, 88792929, 256800625, 765651875, 1284003125, 1394499649, 3828259375, 10329577407, 30988732221, 50045716681, 112239070441, 149211462443, 164609200625, 189411346323, 486680377501, 568234038969, 757618248267, 823046003125, 2272854744801, 17465955121669, 32079304392521, 52074800392607, 5288175377991837, 11195677232989829, 15864526133975511, 37602445618214261, 42303130128484479, 126909390385453437]

private theorem factor_profile {d : ℕ} (hd : d ∈ activeDivisors) :
    (profile d).toFinset = d.primeFactors := by
  have h : activeDivisors.all (fun x =>
      decide ((profile x).prod = x) && (profile x).all trialPrime) = true := by decide +kernel
  have hrow := List.all_eq_true.mp h d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
  have perm := Nat.primeFactorsList_unique hrow.1 (fun p hp => trialPrime_sound (hrow.2 p hp))
  ext p
  simpa only [← Nat.toFinset_factors, List.mem_toFinset] using (perm.mem_iff (a := p))

private theorem possible_base {d : ℕ} (hd : d ∈ activeDivisors) {Q : Finset ℕ}
    (hQ : Q ⊆ d.primeFactors) : d*(∏ q ∈ Q, q) ∈ bases := by
  have h : activeDivisors.all (fun x => decide (∀ A ∈ (profile x).toFinset.powerset,
      x*(∏ q ∈ A, q) ∈ bases)) = true := by decide +kernel
  have hrow := of_decide_eq_true (List.all_eq_true.mp h d hd)
  rw [← factor_profile hd] at hQ
  exact hrow Q (Finset.mem_powerset.mpr hQ)

private theorem base_lower {M : ℕ} (hm : M ∈ bases) : 151875 ≤ M := by
  have h : bases.all (fun x => decide (151875 ≤ x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h M hm)


private def cutoffs : ℕ → List ℕ
  | 151875 => [1283, 247, 115, 69, 48, 35, 27, 22, 18, 15, 13, 12, 10, 9, 8, 7, 7, 6, 6, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 455625 => [741, 143, 66, 40, 27, 20, 16, 13, 11, 9, 8, 7, 6, 5, 5, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 759375 => [574, 110, 51, 31, 21, 16, 12, 10, 8, 7, 6, 5, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 2278125 => [331, 64, 30, 18, 12, 9, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 7155625 => [187, 36, 17, 10, 7, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 29597643 => [92, 18, 8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]
  | 35778125 => [84, 16, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]
  | 88792929 => [53, 10, 5, 3, 2, 1, 1, 1, 1, 1, 1]
  | 256800625 => [31, 6, 3, 2, 1, 1, 1, 1]
  | 765651875 => [18, 3, 2, 1, 1]
  | 1284003125 => [14, 3, 1, 1, 1]
  | 1394499649 => [13, 3, 1, 1]
  | 3828259375 => [8, 2, 1]
  | 10329577407 => [5, 1]
  | 30988732221 => [3, 1]
  | 50045716681 => [2]
  | 112239070441 => [1]
  | 149211462443 => [1]
  | 164609200625 => [1]
  | 189411346323 => [1]
  | 486680377501 => [1]
  | 568234038969 => [1]
  | 757618248267 => [1]
  | 823046003125 => [1]
  | 2272854744801 => []
  | 17465955121669 => []
  | 32079304392521 => []
  | 52074800392607 => []
  | 5288175377991837 => []
  | 11195677232989829 => []
  | 15864526133975511 => []
  | 37602445618214261 => []
  | 42303130128484479 => []
  | 126909390385453437 => []
  | _ => []

private theorem scan00 : scanBase permitted 151875 (cutoffs 151875) = true := by decide +kernel

private theorem scan01 : scanBase permitted 455625 (cutoffs 455625) = true := by decide +kernel

private theorem scan02 : scanBase permitted 759375 (cutoffs 759375) = true := by decide +kernel

private theorem scan03 : scanBase permitted 2278125 (cutoffs 2278125) = true := by decide +kernel

private theorem scan04 : scanBase permitted 7155625 (cutoffs 7155625) = true := by decide +kernel

private theorem scan05 : scanBase permitted 29597643 (cutoffs 29597643) = true := by decide +kernel

private theorem scan06 : scanBase permitted 35778125 (cutoffs 35778125) = true := by decide +kernel

private theorem scan07 : scanBase permitted 88792929 (cutoffs 88792929) = true := by decide +kernel

private theorem scan08 : scanBase permitted 256800625 (cutoffs 256800625) = true := by decide +kernel

private theorem scan09 : scanBase permitted 765651875 (cutoffs 765651875) = true := by decide +kernel

private theorem scan10 : scanBase permitted 1284003125 (cutoffs 1284003125) = true := by decide +kernel

private theorem scan11 : scanBase permitted 1394499649 (cutoffs 1394499649) = true := by decide +kernel

private theorem scan12 : scanBase permitted 3828259375 (cutoffs 3828259375) = true := by decide +kernel

private theorem scan13 : scanBase permitted 10329577407 (cutoffs 10329577407) = true := by decide +kernel

private theorem scan14 : scanBase permitted 30988732221 (cutoffs 30988732221) = true := by decide +kernel

private theorem scan15 : scanBase permitted 50045716681 (cutoffs 50045716681) = true := by decide +kernel

private theorem scan16 : scanBase permitted 112239070441 (cutoffs 112239070441) = true := by decide +kernel

private theorem scan17 : scanBase permitted 149211462443 (cutoffs 149211462443) = true := by decide +kernel

private theorem scan18 : scanBase permitted 164609200625 (cutoffs 164609200625) = true := by decide +kernel

private theorem scan19 : scanBase permitted 189411346323 (cutoffs 189411346323) = true := by decide +kernel

private theorem scan20 : scanBase permitted 486680377501 (cutoffs 486680377501) = true := by decide +kernel

private theorem scan21 : scanBase permitted 568234038969 (cutoffs 568234038969) = true := by decide +kernel

private theorem scan22 : scanBase permitted 757618248267 (cutoffs 757618248267) = true := by decide +kernel

private theorem scan23 : scanBase permitted 823046003125 (cutoffs 823046003125) = true := by decide +kernel

private theorem scan24 : scanBase permitted 2272854744801 (cutoffs 2272854744801) = true := by decide +kernel

private theorem scan25 : scanBase permitted 17465955121669 (cutoffs 17465955121669) = true := by decide +kernel

private theorem scan26 : scanBase permitted 32079304392521 (cutoffs 32079304392521) = true := by decide +kernel

private theorem scan27 : scanBase permitted 52074800392607 (cutoffs 52074800392607) = true := by decide +kernel

private theorem scan28 : scanBase permitted 5288175377991837 (cutoffs 5288175377991837) = true := by decide +kernel

private theorem scan29 : scanBase permitted 11195677232989829 (cutoffs 11195677232989829) = true := by decide +kernel

private theorem scan30 : scanBase permitted 15864526133975511 (cutoffs 15864526133975511) = true := by decide +kernel

private theorem scan31 : scanBase permitted 37602445618214261 (cutoffs 37602445618214261) = true := by decide +kernel

private theorem scan32 : scanBase permitted 42303130128484479 (cutoffs 42303130128484479) = true := by decide +kernel

private theorem scan33 : scanBase permitted 126909390385453437 (cutoffs 126909390385453437) = true := by decide +kernel

private theorem scan_of_mem {M : ℕ} (hm : M ∈ bases) : scanBase permitted M (cutoffs M) = true := by
  simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scan00
  · exact scan01
  · exact scan02
  · exact scan03
  · exact scan04
  · exact scan05
  · exact scan06
  · exact scan07
  · exact scan08
  · exact scan09
  · exact scan10
  · exact scan11
  · exact scan12
  · exact scan13
  · exact scan14
  · exact scan15
  · exact scan16
  · exact scan17
  · exact scan18
  · exact scan19
  · exact scan20
  · exact scan21
  · exact scan22
  · exact scan23
  · exact scan24
  · exact scan25
  · exact scan26
  · exact scan27
  · exact scan28
  · exact scan29
  · exact scan30
  · exact scan31
  · exact scan32
  · exact scan33

/-- In the whole interval up to one trillion, every actual completion in
this infinite exponent class must use one of the two displayed cores. -/
theorem fermatFive_trillion_cases {m c : ℕ} {S : Finset ℕ} (H : Completion (2^5*(2*m+1)) c S)
    (hc : Odd c) (hp : Powerful c) (hcap : c ≤ 1000000000000) :
    c = 18498526875 ∨ c = 166486741875 := by
  obtain ⟨d, hd, hdc⟩ := fermatFive_divisor H hp
  have cut : fermatFiveDivisors.filter (fun x => x ≤ 1000000000000) = activeDivisors := by
    decide +kernel
  have hds : d ∈ activeDivisors := by
    rw [← cut, List.mem_filter]
    exact ⟨hd, by simpa using (Nat.le_of_dvd H.core_pos hdc).trans hcap⟩
  obtain ⟨t, ht⟩ := hdc
  have hn : d*t ≠ 0 := ht ▸ hc.pos.ne'
  obtain ⟨Q, hQ, r, s, hrs⟩ := powerful_cofactor (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
    (ht ▸ hp)
  let M := d*(∏ q ∈ Q, q)
  have hM : M ∈ bases := possible_base hds hQ
  have he : c = M*r^2*s^3 := by rw [ht, hrs]; dsimp [M]; ring
  have ho : Odd (M*r^2*s^3) := he ▸ hc
  have hor : Odd r := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp
    (Nat.odd_mul.mp (Nat.odd_mul.mp ho).1).2
  have hos : Odd s := (Nat.odd_pow_iff (by decide : 3 ≠ 0)).mp (Nat.odd_mul.mp ho).2
  obtain ⟨i, rfl⟩ := hor
  obtain ⟨j, rfl⟩ := hos
  have hx := scanBase_sound (i := i) (j := j) (base_lower hM) (scan_of_mem hM) (he ▸ hcap)
  exact permitted_cases (he.symm ▸ hx) H

theorem trillion_cases_of_mod {a c : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (hc : Odd c) (hp : Powerful c) (hcap : c ≤ 1000000000000) (ha : a % 64 = 32) :
    c = 18498526875 ∨ c = 166486741875 := by
  have he : a = 2^5*(2*(a/64)+1) := by omega
  rw [he] at H
  exact fermatFive_trillion_cases H hc hp hcap

end Erdos1052.ForcedCore
