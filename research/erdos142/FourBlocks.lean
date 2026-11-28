import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-!
# Exact progression-free maxima on intervals of length 4k

The final theorem `Erdos142.FixedRatio.fourfold` gives the upstream maximum for every
natural length k. For k at least five it equals 4k − 4. The exceptions at lengths two,
three, and four are checked by finite enumeration in the Lean kernel.

The proof uses the modular hitting lemma from team note #178207 and the interval lemmas
in the merged lower.R3 reduction. Team notes #180307 and #180367 record the four-block
argument for k ≥ 5. The exceptional lengths are included here in the full classification.
Checked with formal-conjectures at 9097e2f90e66 and its pinned Lean 4.33.1 toolchain.
-/

/- The initial range of the progression-free extremal function

For k ≥ 2, let p be the least prime divisor of k. The disjoint-block
bound is attained up to p(k−1). At the next integer the maximum drops
one below that bound, and the bound remains strict up to pk−1.

The first exceptional length is the known mixed van der Waerden threshold
w₂(k;p). See Landman, Robertson and Culver, *Some New Exact van der Waerden
Numbers*, case II(ii), for k > p, and Maran, Reddy, Sharma and Tripathi,
*A Class of Mixed van der Waerden Numbers*, Corollary 2.6(i), for k = p ≥ 3.
-/

-- uses note #178207
namespace Erdos142.PrimeWindow

/-- A progression of coprime step passes through zero modulo its length. -/
theorem hits_multiple {k d : ℕ} (hk : 0 < k) (hd : d.Coprime k) (a : ℕ) :
    ∃ i < k, k ∣ a + i * d := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d k).2 hd
  let z : ZMod k := -(a : ZMod k) * ↑(u⁻¹)
  refine ⟨z.val, z.val_lt, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val, ← hu]
  simp [z, mul_assoc]

/-- Up to the least-prime-factor threshold, omitting multiples of k hits all k-APs. -/
theorem free_nonmultiples {k N : ℕ} (hk : 2 ≤ k) (hN : N ≤ k.minFac * (k-1)) :
    ({x : ℕ | 1 ≤ x ∧ x ≤ N ∧ ¬k ∣ x} : Set ℕ).IsAPOfLengthFree k := by
  intro T hT hAP
  obtain ⟨a, d, hprog⟩ := hAP
  have hterm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hprog.eq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hstart := hT (hterm 0 (by omega))
  change 1 ≤ a + 0 * d ∧ a + 0 * d ≤ N ∧ ¬ k ∣ a + 0 * d at hstart
  simp only [zero_mul, add_zero] at hstart
  have hlast := hT (hterm (k-1) (by omega))
  change 1 ≤ a + (k-1)*d ∧ a + (k-1)*d ≤ N ∧ ¬ k ∣ a + (k-1)*d at hlast
  by_cases hzero : d = 0
  · subst d
    have hsub : T ⊆ {a} := by
      rw [hprog.eq]
      rintro _ ⟨i, _, rfl⟩
      simp
    calc
      (k : ℕ∞) = T.encard := hprog.card.symm
      _ ≤ ({a} : Set ℕ).encard := Set.encard_mono hsub
      _ = 1 := by simp
  have hd : d < k.minFac := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (k-1) h
    rw [Nat.mul_comm k.minFac] at hN
    omega
  have hc : d.Coprime k := by
    by_contra h
    obtain ⟨q, hq, hqd, hqk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hleft := Nat.minFac_le_of_dvd hq.two_le hqk
    have hright := Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) hqd
    omega
  obtain ⟨i, hi, hdiv⟩ := hits_multiple (by omega) hc a
  exact ((hT (hterm i hi)).2.2 hdiv).elim

theorem progression_hole (a : ℕ) {k p : ℕ} (hk : 2 ≤ k) (hp : 0 < p)
    {S : Finset ℕ} (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃ i < k, a+i*p ∉ S := by
  classical
  by_contra! hall
  let B := (Finset.range k).image (fun i => a+i*p)
  have hinj : Function.Injective (fun i : ℕ => a+i*p) := by
    intro i j hij
    simpa [hp.ne'] using hij
  have hAP : (B : Set ℕ).IsAPOfLength k := by
    refine ⟨a, p, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
      simp [B, Finset.card_image_of_injective _ hinj]
    · ext x
      simp [B]
  have hsub : (B : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hall i (Finset.mem_range.mp hi)
  have hbad := hf _ hsub hAP
  have hgt : (1 : ℕ∞) < k := by exact_mod_cast (show 1 < k by omega)
  exact (not_le_of_gt hgt) hbad

theorem block_hole {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hf : (S : Set ℕ).IsAPOfLengthFree k) (base : ℕ) :
    ∃ i < k, base + 1 + i ∉ S := by
  simpa using progression_hole (base+1) hk (show 0 < 1 by decide) hf

/-- The disjoint blocks of length k give the universal packing bound. -/
theorem block_bound {k N : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ N - N/k := by
  classical
  let D := Finset.Icc 1 N \ S
  have hmap : Finset.range (N/k) ⊆ D.image (fun x => (x-1)/k) := by
    intro j hj
    have hj' : j+1 ≤ N/k := Finset.mem_range.mp hj
    have hmax : (j+1)*k ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hj'
    obtain ⟨i, hi, hn⟩ := block_hole hk hf (j*k)
    refine Finset.mem_image.mpr ⟨j*k+1+i, ?_, ?_⟩
    · apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hn⟩
      rw [Nat.add_mul, Nat.one_mul] at hmax
      omega
    · rw [show j*k+1+i-1 = i + k*j by rw [Nat.mul_comm k]; omega]
      simp [Nat.add_mul_div_left, Nat.div_eq_of_lt hi, show 0 < k by omega]
  have hh := (Finset.card_mono hmap).trans Finset.card_image_le
  dsimp only [D] at hh
  rw [Finset.card_range, Finset.card_sdiff_of_subset hS, Nat.card_Icc] at hh
  have hcard := Finset.card_mono hS
  rw [Nat.card_Icc] at hcard
  omega

/-- Exact finite window for the extremal function in the pinned problem. -/
theorem maxCard_prime_window {k N : ℕ} (hk : 2 ≤ k)
    (hN : N ≤ k.minFac * (k-1)) : Erdos142.r k N = N - N/k := by
  classical
  let C : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
                                    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  change sSup C = N - N/k
  have hub : ∀ v ∈ C, v ≤ N - N/k := by
    rintro v ⟨S, hS, hf, rfl⟩
    exact block_bound hk hS hf
  have hinterval : Finset.Ioc 0 N = Finset.Icc 1 N := by ext; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  let U := Finset.Ioc 0 N
  let M := U.filter (fun x => k ∣ x)
  let A := U \ M
  have hAsub : A ⊆ Finset.Icc 1 N := by
    rw [← hinterval]
    exact Finset.sdiff_subset
  have hAf : (A : Set ℕ).IsAPOfLengthFree k := by
    have hsub : (A : Set ℕ) ⊆ {x : ℕ | 1 ≤ x ∧ x ≤ N ∧ ¬ k ∣ x} := by
      intro x hx
      have hh := Finset.mem_sdiff.mp hx
      have hI := Finset.mem_Ioc.mp hh.1
      exact ⟨hI.1, hI.2, fun h => hh.2 (Finset.mem_filter.mpr ⟨hh.1,h⟩)⟩
    exact fun T hT hAP => free_nonmultiples hk hN T (hT.trans hsub) hAP
  have hcard : A.card = N - N/k := by
    change (U \ M).card = _
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [U, Nat.card_Ioc, Nat.Ioc_filter_dvd_card_eq_div]
  have hmem : N-N/k ∈ C := ⟨A, hAsub, hAf, hcard⟩
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hub) (le_csSup ⟨_,hub⟩ hmem)

end Erdos142.PrimeWindow

/- The modular hitting and disjoint-block lemmas above are from @zeemy23,
team note #178207, PrimeWindow.lean at 13e9b784013efe45cda3103886292882bee0f19c.
The following three interval lemmas are from @mucoucah, merged reduction lower.R3. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3

open Asymptotics Erdos142 Filter
open scoped Topology

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

end OMA.R_Erdos142_erdos_142_variants_lower_R3

namespace Erdos142.FixedRatio

open Erdos142.PrimeWindow OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Avoiding a shorter nontrivial progression also rules out every longer one. -/
theorem maxCard_mono_length {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) (N : ℕ) :
    r m N ≤ r k N := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer (k := m) (by omega) N
  rw [hcard]
  apply card_le_r hS ((apFree_iff (by omega : 1 < k)).2 ?_)
  rintro ⟨a, d, hd, hterms⟩
  exact (apFree_iff (by omega : 1 < m)).1 hfree
    ⟨a, d, hd, fun i hi => hterms i (hi.trans_le hmk)⟩

/-- A shorter length coprime to every feasible step can attain the block bound for k. -/
theorem exact_of_modulus {q m k N : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k)
    (hprime : q < m.minFac) (hlo : q * k ≤ N) (hhi : N ≤ (q + 1) * (m - 1)) :
    r k N = N - q := by
  have hmpos : m - 1 < m := by omega
  have hh : N < (q + 1) * m := hhi.trans_lt (Nat.mul_lt_mul_of_pos_left hmpos (by omega))
  have hdivm : N / m = q := Nat.div_eq_of_lt_le ((Nat.mul_le_mul_left q hmk).trans hlo) hh
  have hdivk : N / k = q := Nat.div_eq_of_lt_le hlo (hh.trans_le (Nat.mul_le_mul_left _ hmk))
  have hw : N ≤ m.minFac * (m - 1) := hhi.trans (Nat.mul_le_mul_right _ hprime)
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) N
  apply le_antisymm
  · simpa only [hcard, hdivk] using (show r k N ≤ N - N / k by
      rw [hcard]; exact block_bound (by omega) hS hfree)
  · simpa only [maxCard_prime_window hm hw, hdivm] using maxCard_mono_length hm hmk N

/-- When q is fixed, every interval beginning at q*k in the stated range attains
    the bound from q disjoint length-k blocks. -/
theorem exact_fixed_ratio_window {q k N : ℕ} (hq : 1 ≤ q) (hlo : q * k ≤ N)
    (hhi : N + (q + 1) * q.factorial ≤ (q + 1) * k) : r k N = N - q := by
  let F := q.factorial
  let b := (k - 1) / F
  let m := 1 + F * b
  have hF : 0 < F := Nat.factorial_pos _
  have hlarge : (q + 1) * F ≤ k := by dsimp [F]; nlinarith only [hlo, hhi]
  have h2F : 2 * F ≤ k := (Nat.mul_le_mul_right F (by omega : 2 ≤ q + 1)).trans hlarge
  have hdecomp : F * b + (k - 1) % F = k - 1 := Nat.div_add_mod _ _
  have hrem := Nat.mod_lt (k - 1) hF
  have hmk : m ≤ k := by dsimp [m]; omega
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hgap : k ≤ (m - 1) + F := by dsimp [m]; omega
  have hcop : m.Coprime F := by dsimp [m]; simp
  have hprime : q < m.minFac := (Nat.coprime_factorial_iff (by omega : m ≠ 1)).mp hcop
  apply exact_of_modulus hm hmk hprime hlo
  have h := Nat.mul_le_mul_left (q + 1) hgap
  rw [Nat.mul_add] at h
  change N + (q + 1) * F ≤ (q + 1) * k at hhi
  omega

/-- In particular, exactly q deletions are needed in [1,q*k] once k ≥ (q+1)q!. -/
theorem maxCard_fixed_multiple {q k : ℕ} (hq : 1 ≤ q) (hk : (q + 1) * q.factorial ≤ k) :
    r k (q * k) = q * k - q := by
  apply exact_fixed_ratio_window hq le_rfl
  simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_le_add_left hk (q * k)

end Erdos142.FixedRatio

namespace Erdos142.FixedRatio

open Erdos142.PrimeWindow OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- An integer coprime to 6 always occurs in the four positions ending at k. -/
private theorem nearby_modulus {k : ℕ} (hk : 20 ≤ k) :
    ∃ m, 2 ≤ m ∧ m ≤ k ∧ k ≤ m + 3 ∧ 4 < m.minFac := by
  obtain ⟨m, hle, hgap, hodd, hthree⟩ :
      ∃ m : ℕ, m ≤ k ∧ k ≤ m + 3 ∧ m % 2 = 1 ∧ m % 3 ≠ 0 := by
    by_cases h0 : k % 6 = 0
    · exact ⟨k - 1, by omega, by omega, by omega, by omega⟩
    by_cases h5 : k % 6 = 5
    · exact ⟨k, le_rfl, by omega, by omega, by omega⟩
    exact ⟨6 * (k / 6) + 1, by omega, by omega, by omega, by omega⟩
  refine ⟨m, by omega, hle, hgap, ?_⟩
  apply Or.resolve_left (Nat.le_minFac'.2 ?_) (by omega : m ≠ 1)
  intro p hp hdiv
  by_contra! hsmall
  interval_cases p <;> omega

/-- Four candidate omissions when k is small. -/
private def holes4 (k : ℕ) : Finset ℕ :=
  let m := if k % 6 = 0 then k - 1 else if k % 6 = 5 then k else 6 * (k / 6) + 1
  (Finset.range 4).image (fun j => 1 + 3 * (k - m) + j * m)

private theorem four_holes_lower {k : ℕ} (hk : 5 ≤ k) (hsmall : k < 20) :
    4*k - 4 ≤ r k (4*k) := by
  have cert : ∀ j : Fin 15, let k := j.val + 5
      ∀ a : Fin (4*k+1), ∀ d : Fin 5, 0 < a.val → 0 < d.val →
        a.val + (k-1)*d.val ≤ 4*k → ∃ i : Fin k, a.val + i.val*d.val ∈ holes4 k := by
    decide
  have checked := cert ⟨k-5, by omega⟩
  dsimp only at checked
  rw [show k-5+5=k by omega] at checked
  let U := Finset.Icc 1 (4*k)
  let S := U \ holes4 k
  have hcard : (holes4 k).card ≤ 4 := by
    unfold holes4
    exact Finset.card_image_le.trans (le_of_eq (Finset.card_range 4))
  have hlower := Finset.le_card_sdiff (holes4 k) U
  rw [show U.card = 4*k by simp [U, Nat.card_Icc]] at hlower
  refine (show 4*k - 4 ≤ S.card by dsimp only [S]; omega).trans (card_le_r Finset.sdiff_subset ?_)
  apply (apFree_iff (by omega : 1 < k)).2
  rintro ⟨a,d,hd,ht⟩
  have hstart := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (ht 0 (by omega))).1
  have hend := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (ht (k-1) (by omega))).1
  simp only [Nat.zero_mul, Nat.add_zero] at hstart
  have hd4 : d < 5 := by
    by_contra! h
    have := Nat.mul_le_mul_left (k-1) h
    omega
  obtain ⟨i, hi⟩ := checked ⟨a, by omega⟩ ⟨d, hd4⟩ hstart.1 hd hend.2
  exact (Finset.mem_sdiff.mp (ht i.val i.isLt)).2 hi

/-- For every length k ≥ 5 the maximum on [1,4k] is 4k−4. -/
theorem maxCard_four_blocks {k : ℕ} (hk : 5 ≤ k) : r k (4*k) = 4*k - 4 := by
  by_cases hlarge : 20 ≤ k
  · obtain ⟨m, hm, hle, hgap, hp⟩ := nearby_modulus hlarge
    exact exact_of_modulus hm hle hp le_rfl (by omega)
  · apply le_antisymm _ (four_holes_lower hk (by omega))
    obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer (k := k) (by omega) (4*k)
    simpa only [hcard, Nat.mul_div_cancel 4 (by omega : 0 < k)] using
      (show r k (4*k) ≤ 4*k - 4*k/k by rw [hcard]; exact block_bound (by omega) hS hf)

end Erdos142.FixedRatio

namespace Erdos142.FixedRatio

open Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- An arithmetic progression lying wholly within one half of the interval. -/
private abbrev localAP (k lo hi : ℕ) (S : Finset ℕ) : Prop :=
  ∃ d ∈ Icc 1 ((hi-lo)/(k-1)), ∃ a ∈ Icc lo (hi-(k-1)*d),
    ∀ i ∈ range k, a + i*d ∈ S

/-- Discard halves already containing a progression before testing pairs of halves. -/
private abbrev candidateHalves (k lo hi n : ℕ) : Finset (Finset ℕ) :=
  ((Icc lo hi).powersetCard n).filter (fun S => ¬ localAP k lo hi S)

private abbrev splitCert (k N b cut : ℕ) : Prop :=
  ∀ j : Fin (b+2), ∀ A ∈ candidateHalves k 1 cut j.val,
    ∀ B ∈ candidateHalves k (cut+1) N (b+1-j.val),
      ∃ d ∈ Icc 1 ((N-1)/(k-1)), ∃ a ∈ Icc 1 (N-(k-1)*d),
        ∀ i ∈ range k, a + i*d ∈ A ∨ a + i*d ∈ B

private theorem upper_from_split {k N b cut : ℕ} (hk : 1 < k) (cert : splitCert k N b cut) :
    r k N ≤ b := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk N
  by_contra! h
  obtain ⟨U, hUS, hU⟩ := exists_subset_card_eq (s := S) (by omega : b+1 ≤ S.card)
  let A := U.filter (· ≤ cut)
  let B := U \ A
  have hAU : A ⊆ U := filter_subset _ _
  have hAc : A.card ≤ b+1 := (card_mono hAU).trans_eq hU
  have hA : A ⊆ Icc 1 cut := by
    intro x hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hS (hUS (hAU hx)))).1, (mem_filter.mp hx).2⟩
  have hB : B ⊆ Icc (cut+1) N := by
    intro x hx
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hx
    have hc : ¬ x ≤ cut := fun hle => hn (mem_filter.mpr ⟨hu, hle⟩)
    exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp (hS (hUS hu))).2⟩
  have hBc : B.card = b+1-A.card := by rw [show B = U \ A from rfl, card_sdiff_of_subset hAU, hU]
  have hlocal {T : Finset ℕ} (hTS : T ⊆ S) (lo hi : ℕ) : ¬ localAP k lo hi T := by
    rintro ⟨d, hd, a, _, hterms⟩
    exact (apFree_iff hk).1 hf ⟨a, d, (mem_Icc.mp hd).1,
      fun i hi => hTS (hterms i (mem_range.mpr hi))⟩
  obtain ⟨d, hd, a, _, hAP⟩ := cert ⟨A.card, by omega⟩ A
    (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hA, rfl⟩, hlocal (hAU.trans hUS) _ _⟩) B
    (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hB, hBc⟩, hlocal (sdiff_subset.trans hUS) _ _⟩)
  have hunion : A ∪ B = U := union_sdiff_of_subset hAU
  exact (apFree_iff hk).1 hf ⟨a, d, (mem_Icc.mp hd).1, fun i hi =>
    hUS (hunion ▸ mem_union.mpr (hAP i (mem_range.mpr hi)))⟩

private theorem lower_from_witness {k N : ℕ} (hk : 1 < k) (S : Finset ℕ) (hS : S ⊆ Icc 1 N)
    (hmiss : ∀ a ∈ Icc 1 N, ∀ d ∈ Icc 1 N, ∃ i ∈ range k, a+i*d ∉ S) :
    S.card ≤ r k N := by
  apply card_le_r hS ((apFree_iff hk).2 ?_)
  rintro ⟨a,d,hd,ht⟩
  have ha : a ∈ Icc 1 N := by simpa using hS (ht 0 (by omega))
  have h1 : a+d ≤ N := by simpa using (mem_Icc.mp (hS (ht 1 hk))).2
  obtain ⟨i, hi, hno⟩ := hmiss a ha d (mem_Icc.mpr ⟨hd, by omega⟩)
  exact hno (ht i (mem_range.mp hi))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem maxCard_three_twelve : r 3 12 = 6 := by
  apply le_antisymm (upper_from_split (cut := 6) (by decide) (by decide))
  let S : Finset ℕ := {2,4,5,9,11,12}
  have hc : S.card = 6 := by decide
  rw [← hc]
  exact lower_from_witness (by decide) S (by decide) (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem maxCard_four_sixteen : r 4 16 = 10 := by
  apply le_antisymm (upper_from_split (cut := 8) (by decide) (by decide))
  let S : Finset ℕ := {2,3,5,8,9,10,12,13,15,16}
  have hc : S.card = 10 := by decide
  rw [← hc]
  exact lower_from_witness (by decide) S (by decide) (by decide)

end Erdos142.FixedRatio

namespace Erdos142.FixedRatio

set_option maxRecDepth 16000 in
theorem maxCard_two_eight : r 2 8 = 1 := by
  apply le_antisymm (upper_from_split (cut := 4) (by decide) (by decide))
  let S : Finset ℕ := {1}
  have hc : S.card = 1 := by decide
  rw [← hc]
  exact lower_from_witness (by decide) S (by decide) (by decide)

/-- The exact maximum at interval length four times the progression length. -/
theorem fourfold (k : ℕ) : r k (4*k) =
    match k with
    | 0 => 0
    | 1 => 4
    | 2 => 1
    | 3 => 6
    | 4 => 10
    | n + 5 => 4*(n+5)-4 := by
  match k with
  | 0 => exact Set.IsAPOfLengthFree.maxCard_zero 0
  | 1 => exact Set.IsAPOfLengthFree.maxCard_one 4
  | 2 => exact maxCard_two_eight
  | 3 => exact maxCard_three_twelve
  | 4 => exact maxCard_four_sixteen
  | n + 5 => exact maxCard_four_blocks (k := n + 5) (by omega)

end Erdos142.FixedRatio
