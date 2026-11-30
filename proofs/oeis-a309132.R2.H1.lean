import OMAReductions.R_oeis_a309132_R2

/-!
# The Bernoulli denominator condition implies the Giuga congruence

Multiply the von Staudt–Clausen identity by the product of the primes
appearing in it. Reducing modulo one such prime isolates its complementary
factor. The denominator assumption gives a second congruence for the same
integer, which yields the Giuga condition.
-/

namespace A309132Giuga

open Finset OMA.S_oeis_a309132 OMA.R_oeis_a309132_R2

private theorem num_add_dvd (n : ℕ) (hn : 1 < n) (ha : a n = 1)
    (s : ℕ) (hs : (bernoulli (n-1)).den = n*s) :
    (n : ℤ) ∣ (bernoulli (n-1)).num + (s : ℤ) := by
  have hz : ((F n).num : ℚ) = F n := Rat.coe_int_num_of_den_eq_one ha
  let B := bernoulli (n-1)
  change B.den = n*s at hs
  change ((F n).num : ℚ) = (B.num : ℚ)/n + (B.den : ℚ)/n^2 at hz
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have q : ((B.num * n + B.den : ℤ) : ℚ) = (((F n).num * n^2 : ℤ) : ℚ) := by
    push_cast
    rw [hz]
    field_simp
  have z : (B.num * n + B.den : ℤ) = (F n).num * n^2 := by exact_mod_cast q
  have hnz : (n : ℤ) ≠ 0 := by positivity
  have e : (B.num + (s : ℤ)) * (n : ℤ) = ((F n).num * n) * (n : ℤ) := by
    rw [hs, Nat.cast_mul] at z
    linear_combination z
  exact ⟨(F n).num, by simpa [mul_comm] using mul_right_cancel₀ hnz e⟩

private theorem product_sum (T : Finset ℕ) (hpos : ∀ q ∈ T, 0<q) :
    ((∏ q ∈ T, q : ℕ) : ℚ) * ∑ q ∈ T, (1 : ℚ)/q =
      ((∑ q ∈ T, ∏ r ∈ T.erase q, r : ℕ) : ℚ) := by
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hpos q hq).ne'
  rw [← Finset.mul_prod_erase T (fun r => (r : ℚ)) hq]
  field_simp

theorem congruence {n p : ℕ} (hn : 1<n) (hnp : ¬ n.Prime)
    (ha : a n=1) (hp : p.Prime) (hpn : p∣n) (hK : (p-1)∣(n-1)) :
    p ∣ n/p-1 := by
  have hdn := dvd_den_of_a n hn ha
  have hnodd : Odd n := by
    rcases Nat.even_or_odd n with he|ho
    · exfalso
      obtain ⟨j,hj⟩ := he
      have h4 : 4≤n := by
        by_contra! h
        have e : n=2 := by omega
        exact hnp (e ▸ Nat.prime_two)
      have hodd : Odd (n-1) := ⟨j-1, by omega⟩
      rw [bernoulli_eq_zero_of_odd hodd (by omega)] at hdn
      have h1 : n ∣ 1 := by simpa using hdn
      have hle := Nat.le_of_dvd Nat.zero_lt_one h1
      omega
    · exact ho
  obtain ⟨k,hk⟩ := hnodd
  have hnarg : n-1=2*k := by omega
  let B := bernoulli (n-1)
  let S := (range (2*k+2)).filter (fun q => q.Prime ∧ (q-1)∣2*k)
  let T := S.erase p
  let D := ∏ q ∈ S, q
  let Q := ∏ q ∈ T, q
  let M := ∑ q ∈ T, ∏ r ∈ T.erase q, r
  have hpS : p∈S := by
    have hle := Nat.le_of_dvd (show 0<n by omega) hpn
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),hp,?_⟩
    simpa only [hnarg] using hK
  have hD : D = p * Q := (Finset.mul_prod_erase S (fun x => x) hpS).symm
  have htq (q : ℕ) (hq : q ∈ T) : q.Prime ∧ q ≠ p :=
    ⟨(mem_filter.mp (mem_erase.mp hq).2).2.1, (mem_erase.mp hq).1⟩
  have hpQ : ¬ p∣Q := by
    intro h
    obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact (htq q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htq q hq).1).mp hd).symm
  have hDen : B.den ∣ D := by
    simpa only [B,hnarg,D,S] using den_dvd_prod k
  obtain ⟨r,hr⟩ := hDen
  obtain ⟨s,hs⟩ := (show n∣B.den from hdn)
  obtain ⟨t,ht⟩ := hpn
  have hDs : D = n*(s*r) := by rw [hr,hs,mul_assoc]
  have hQe : Q = t*(s*r) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← hD,hDs,ht]
    ring
  have hNum := num_add_dvd n hn ha s hs
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  rw [← Finset.add_sum_erase S _ hpS] at hI
  have hBs : B = (I : ℚ) - 1/(p:ℚ) - ∑ q ∈ T, (1 : ℚ)/q := by
    have hb : B = bernoulli (2*k) := by simp only [B,hnarg]
    rw [hb]
    change (I:ℚ) = bernoulli (2*k) + (1/(p:ℚ) + ∑ q ∈ T, (1 : ℚ)/q) at hI
    linear_combination -hI
  have hM : (Q : ℚ) * ∑ q ∈ T, (1 : ℚ)/q = (M : ℚ) :=
    product_sum T (fun q hq => (htq q hq).1.pos)
  have hpz : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hB1 : B * (D : ℚ) = ((I * D - Q - p * M : ℤ) : ℚ) := by
    rw [hBs,hD]
    push_cast
    have hf : (1/(p:ℚ)) * ((p:ℚ)*(Q:ℚ)) = (Q:ℚ) := by field_simp
    have hm : (∑ q ∈ T, (1 : ℚ)/q) * ((p:ℚ)*(Q:ℚ)) = (p:ℚ)*(M:ℚ) := by
      linear_combination (p:ℚ) * hM
    rw [sub_mul, sub_mul, hf, hm]
  have hB2 : B * (D : ℚ) = ((B.num * r : ℤ) : ℚ) := by
    rw [hr]
    push_cast
    rw [← mul_assoc,Rat.mul_den_eq_num]
  have hNume : B.num * (r : ℤ) = I * (D:ℤ) - (Q:ℤ) - (p:ℤ)*(M:ℤ) := by
    exact_mod_cast hB2.symm.trans hB1
  have hPadd : (p:ℤ) ∣ B.num * (r:ℤ) + (Q:ℤ) := by
    refine ⟨I * Q - M, ?_⟩
    rw [hNume,hD]; push_cast; ring
  have hPnum : (p:ℤ) ∣ (B.num + (s:ℤ)) * (r:ℤ) :=
    dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.mpr (show p∣n from ⟨t,ht⟩)).trans hNum) _
  have hdif : (p:ℤ) ∣ (s:ℤ)*(r:ℤ) - (Q:ℤ) := by
    have e : (s:ℤ)*(r:ℤ) - (Q:ℤ) =
        (B.num+(s:ℤ))*(r:ℤ) - (B.num*(r:ℤ)+(Q:ℤ)) := by ring
    rw [e]
    exact dvd_sub hPnum hPadd
  have hfactor : (p:ℤ) ∣ ((t:ℤ)-1) * ((s:ℤ)*(r:ℤ)) := by
    rw [hQe] at hdif
    push_cast at hdif
    have e : ((t:ℤ)-1)*((s:ℤ)*(r:ℤ)) =
        -((s:ℤ)*(r:ℤ) - (t:ℤ)*((s:ℤ)*(r:ℤ))) := by ring
    rw [e]
    exact dvd_neg.mpr hdif
  have hpNot : ¬ (p:ℤ) ∣ ((s:ℤ)*(r:ℤ)) := by
    intro hd
    apply hpQ
    rw [hQe]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd) t
  have hPrime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hFin := (hPrime.dvd_or_dvd hfactor).resolve_right hpNot
  have ht0 : 1 ≤ t := by
    by_contra! h
    have he : t=0 := by omega
    simp [he] at ht
    omega
  have hsub : (p:ℤ) ∣ (((t-1):ℕ):ℤ) := by simpa only [Int.ofNat_sub ht0, Nat.cast_one] using hFin
  have hdiv : n/p=t := by rw [ht, Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv]
  exact_mod_cast hsub

end A309132Giuga

theorem OMA.solution : OMA.R_oeis_a309132_R2.H1 := by
  intro n hn hnp _ hK ha p hp hpn
  exact A309132Giuga.congruence hn hnp ha hp hpn (hK p hp hpn)
