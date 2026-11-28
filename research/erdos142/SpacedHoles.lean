import research.erdos142.FourBlocks

/-!
# Spaced holes in intervals of length qk + e

Suppose every integer between 1 and q is coprime to m, and m ≤ k. The q points
with spacing m and first point 1 + e + (q−1)(k−m) meet every nonconstant
k-term progression in [1,qk+e] when q+e<k and e+(q−1)(k−m)<k.
The disjoint blocks then certify that q is the minimum number of holes.

This generalizes the initial-range constructions in team notes #178207,
#183755, and #186035 and the short-interval work of @MechaNuggan. The
modular hitting lemma is due to @zeemy23. The imported interval lemmas are
from @mucoucah's lower.R3. The equally spaced holes are the exceptional colors
in the construction of Landman, Robertson and Culver, Section 3, parts III–IV
of *Some New Exact van der Waerden Numbers* (https://arxiv.org/abs/math/0507019).
-/

-- uses note #178207
namespace Erdos142.FixedRatio

open Erdos142.PrimeWindow OMA.R_Erdos142_erdos_142_variants_lower_R3

private theorem hits_residue {m d : ℕ} (hd : 0 < d) (hc : m.Coprime d) (s a : ℕ) :
    ∃ u < d, s+u*m ≡ a [MOD d] := by
  have hpad := Nat.mul_le_mul_left (a+1) hd
  rw [Nat.mul_one] at hpad
  let b := s+((a+1)*d-a)
  obtain ⟨u, hu, hdiv⟩ := hits_multiple hd hc b
  refine ⟨u, hu, ?_⟩
  change (s+u*m)%d = a%d
  have heq : s+u*m+(a+1)*d = b+u*m+a := by dsimp [b]; omega
  calc
    _ = (s+u*m+(a+1)*d)%d := by simp
    _ = (b+u*m+a)%d := by rw [heq]
    _ = a%d := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod]

/-- A matching residue strictly between a-d and a+kd is one of the k terms. -/
private theorem occurs_of_modEq {a x k d : ℕ}
    (hlo : a < x+d) (hhi : x < a+k*d) (hc : x ≡ a [MOD d]) :
    ∃ i < k, a+i*d=x := by
  have hax : a ≤ x := by
    by_contra! h
    have hdiv := (Nat.modEq_iff_dvd' h.le).mp hc
    have := Nat.le_of_dvd (by omega : 0 < a-x) hdiv
    omega
  obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hax).mp hc.symm
  rw [Nat.mul_comm d i] at hi
  have hit : a+i*d=x := by omega
  refine ⟨i, ?_, hit⟩
  by_contra! hn
  have := Nat.mul_le_mul_right d hn
  omega

/-- Consecutive matching holes are dm apart. The first and last groups of d
    holes cover the two ends of each residue class. -/
private theorem spaced_hole_hits {q k m e a d : ℕ} (hd : 0 < d) (hdq : d ≤ q)
    (hmk : m ≤ k) (hc : m.Coprime d) (hstart : 1+e+(q-1)*(k-m) ≤ k)
    (ha : 0 < a) (hk : 0 < k) (hend : a+(k-1)*d ≤ q*k+e) :
    ∃ i < k, ∃ j < q, a+i*d=1+e+(q-1)*(k-m)+j*m := by
  let s := 1+e+(q-1)*(k-m)
  obtain ⟨u, hu, hr⟩ := hits_residue hd hc s a
  let last := (q-1-u)/d
  let idx := fun t : ℕ => u+d*t
  let pos := fun t : ℕ => s+idx t*m
  have hdec := Nat.div_add_mod (q-1-u) d
  have hrem := Nat.mod_lt (q-1-u) hd
  have hjlast : idx last < q := by dsimp [idx,last]; omega
  have hlastlo : q-d ≤ idx last := by dsimp [idx,last]; omega
  have hgap := Nat.mul_le_mul_right (k-m) (show q-d ≤ q-1 by omega)
  have hdecomp : (q-d)*k = (q-d)*m+(q-d)*(k-m) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hmk]
  have hright : (q-d)*k+e < pos last := by
    have hle := Nat.mul_le_mul_right m hlastlo
    dsimp only [pos,s]
    omega
  have hqk : (q-d)*k+d*k = q*k := by rw [← Nat.add_mul, Nat.sub_add_cancel hdq]
  have hkd : (k-1)*d+d = d*k := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega, Nat.mul_comm]
  have hend' : a < pos last+d := by omega
  have hex : ∃ t, a < pos t+d := ⟨last,hend'⟩
  let t := Nat.find hex
  have hmin : a < pos t+d := Nat.find_spec hex
  have htlast : t ≤ last := Nat.find_min' hex hend'
  have hupper : pos t < a+k*d := by
    by_cases hz : t=0
    · have h1 := Nat.mul_le_mul_left u hmk
      have h2 := Nat.mul_le_mul_right k hu
      rw [Nat.succ_mul] at h2
      rw [hz]
      dsimp [pos,idx,s]
      rw [Nat.mul_comm k d]
      omega
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have hbefore : ¬ a < pos n+d := Nat.find_min hex (show n<t by omega)
      have hnext : pos t = pos n+d*m := by rw [hn]; dsimp [pos,idx]; ring
      have hstep := Nat.mul_le_mul_left d hmk
      rw [Nat.mul_comm d k] at hstep
      omega
  have hmod : pos t ≡ a [MOD d] := by
    have hx : pos t = s+u*m+(t*m)*d := by dsimp [pos,idx]; ring
    change pos t%d = a%d
    rw [hx]
    simpa [Nat.ModEq] using hr
  obtain ⟨i, hilt, hie⟩ := occurs_of_modEq hmin hupper hmod
  have hidx : idx t ≤ idx last := Nat.add_le_add_left (Nat.mul_le_mul_left d htlast) u
  exact ⟨i, hilt, idx t, hidx.trans_lt hjlast, hie⟩

/-- The spaced-hole criterion on the whole indicated window above qk. -/
theorem spaced_holes_window {q k m e : ℕ} (hq : 1 ≤ q) (hm : 2 ≤ m) (hmk : m ≤ k)
    (hprime : q < m.minFac) (hsteps : q+e < k) (hgap : e+(q-1)*(k-m) < k) :
    r k (q*k+e) = q*k+e-q := by
  let N := q*k+e
  let s := 1+e+(q-1)*(k-m)
  let H := (Finset.range q).image (fun j => s+j*m)
  let U := Finset.Icc 1 N
  let S := U \ H
  have hsmall : e < k := by omega
  have hdiv : N/k=q := by
    dsimp [N]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0<k), Nat.div_eq_of_lt hsmall]
    omega
  obtain ⟨T, hT, hfT, hcard⟩ := exists_maximizer (k := k) (by omega) N
  apply le_antisymm
  · change r k N ≤ N-q
    rw [hcard, ← hdiv]
    exact block_bound (by omega) hT hfT
  have hsize : H.card ≤ q := Finset.card_image_le.trans (le_of_eq (Finset.card_range q))
  have hS := Finset.le_card_sdiff H U
  rw [show U.card = N by simp [U,Nat.card_Icc]] at hS
  refine (show N-q ≤ S.card by dsimp only [S]; omega).trans (card_le_r Finset.sdiff_subset ?_)
  apply (apFree_iff (by omega : 1<k)).2
  rintro ⟨a,d,hd,ht⟩
  have ha := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (ht 0 (by omega))).1
  have he := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (ht (k-1) (by omega))).1
  simp only [Nat.zero_mul, Nat.add_zero] at ha
  have hend : a+(k-1)*d ≤ q*k+e := he.2
  have hdq : d ≤ q := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left (k-1) h
    have h2 : (k-1)*q+q=q*k := by
      rw [← Nat.succ_mul, show (k-1).succ = k by omega, Nat.mul_comm]
    rw [Nat.mul_succ] at h1
    omega
  have hc : m.Coprime d := by
    by_contra h
    obtain ⟨p, hp, hpm, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hge := Nat.minFac_le_of_dvd hp.two_le hpm
    have hle := Nat.le_of_dvd hd hpd
    omega
  obtain ⟨i, hi, j, hj, eq⟩ := spaced_hole_hits hd hdq hmk hc (by omega) ha.1 (by omega) hend
  have hmem : s+j*m ∈ H := Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  exact (Finset.mem_sdiff.mp (ht i hi)).2 (eq ▸ hmem)

/-- The endpoint qk of the q-th disjoint block. -/
theorem spaced_holes_at_multiple {q k m : ℕ} (hq : 1 ≤ q) (hm : 2 ≤ m) (hmk : m ≤ k)
    (hprime : q < m.minFac) (hsteps : q < k) (hgap : (q-1)*(k-m) < k) :
    r k (q*k) = q*k-q := by
  simpa using spaced_holes_window (e := 0) hq hm hmk hprime (by omega) (by simpa using hgap)


/-- A uniform choice of spacing from the progression 1 modulo the primorial. -/
theorem spaced_primorial_window {q k e : ℕ} (hq : 1 ≤ q) (hk : primorial q < k)
    (hsteps : q+e < k) (hgap : e+(q-1)*(primorial q-1) < k) :
    r k (q*k+e) = q*k+e-q := by
  let P := primorial q
  let m := 1+P*((k-1)/P)
  have hP : 0 < P := primorial_pos q
  have hPk : P < k := hk
  have hpos := Nat.mul_pos hP (Nat.div_pos (show P ≤ k-1 by omega) hP)
  have hdec := Nat.div_add_mod (k-1) P
  have hrem := Nat.mod_lt (k-1) hP
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmk : m ≤ k := by dsimp [m]; omega
  have hdiff : k-m ≤ P-1 := by dsimp [m]; omega
  have hc : m.Coprime P := by dsimp [m]; simp
  have hp : q < m.minFac := by
    by_contra! h
    have hprime := Nat.minFac_prime (by omega : m ≠ 1)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨_,hprime,Nat.minFac_dvd m,hprime.dvd_primorial_iff.2 h⟩) hc
  have hx := Nat.mul_le_mul_left (q-1) hdiff
  apply spaced_holes_window hq hm hmk hp hsteps
  change e+(q-1)*(P-1) < k at hgap
  omega

/-- An elementary sufficient bound requiring only q, k, and the extra length e. -/
theorem spaced_exponential_window {q k e : ℕ} (hq : 1 ≤ q) (h : e+q*4^q < k) :
    r k (q*k+e) = q*k+e-q := by
  have hp := primorial_le_four_pow q
  have hpow : 1 ≤ 4^q := by
    have hpositive : 0 < (4 : ℕ)^q := by positivity
    omega
  have hqbound : q ≤ q*4^q := by simpa using Nat.mul_le_mul_left q hpow
  have hfour : 4^q ≤ q*4^q := by simpa using Nat.mul_le_mul_right (4^q) hq
  have hcost := Nat.mul_le_mul (show q-1 ≤ q by omega) (show primorial q-1 ≤ 4^q by omega)
  exact spaced_primorial_window hq (by omega) (by omega) (by omega)

/-- Six holes suffice on every interval from 6k through 7k−26 for k ≥ 26. -/
theorem six_blocks_window {k e : ℕ} (he : e+25 < k) : r k (6*k+e) = 6*k+e-6 := by
  have wheel : ∀ r : Fin 30, ∃ t : Fin 6,
      (r.val+30-t.val)%2 = 1 ∧ (r.val+30-t.val)%3 ≠ 0 ∧ (r.val+30-t.val)%5 ≠ 0 := by
    decide
  obtain ⟨t,h2,h3,h5⟩ := wheel ⟨k%30,Nat.mod_lt _ (by decide)⟩
  dsimp only at h2 h3 h5
  let m := k-t.val
  have ht := t.isLt
  have hkm := Nat.div_add_mod k 30
  have hm2 : m%2 = 1 := by dsimp [m]; omega
  have hm3 : m%3 ≠ 0 := by dsimp [m]; omega
  have hm5 : m%5 ≠ 0 := by dsimp [m]; omega
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hp : 6 < m.minFac := by
    apply Or.resolve_left (Nat.le_minFac'.2 ?_) (by omega : m ≠ 1)
    intro p hp hdvd
    by_contra! hsmall
    interval_cases p <;> omega
  apply spaced_holes_window (m := m) (by decide) hm (by dsimp [m]; omega) hp (by omega)
  dsimp [m]
  omega

end Erdos142.FixedRatio
