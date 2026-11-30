import research.erdos1052.FiveDirectedProfile

/-!
# A larger rectangle for the two- and five-supported roots

The complement is bounded by the existing fiber estimates. Keeping more
indices in the checked product reduces the numerical tail.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def directedRootTailLoss : ℚ := 4*(5/(4*(2:ℚ)^20)+1/(4*(5:ℚ)^8))

private abbrev rootWeight (rows : List ParentWeight) (q : ℕ) : ℚ :=
  abundance q * profileWeight rows q

def directedRootFactor (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  let p := 2^i*5^j-1
  if Odd (i+j) then
    if p≤30000 then
      if p.Prime then rootWeight rows p else 1
    else if permittedParent 1 ∅ p then terminalFactor p else 1
  else 1

def directedRootUnfilteredRectangle (rows : List ParentWeight) : ℚ :=
  ∏ i ∈ Finset.Icc 1 20, ∏ j ∈ Finset.range 9, directedRootFactor rows i j

/-- The root rectangle after excluding indices whose corresponding prime is absent. -/
def directedRootFilteredFactor (keep : ℕ → Bool) (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  if keep (2^i*5^j-1) then directedRootFactor rows i j else 1

def directedRootRectangle (keep : ℕ → Bool) (rows : List ParentWeight) : ℚ :=
  ∏ i ∈ Finset.Icc 1 20, ∏ j ∈ Finset.range 9, directedRootFilteredFactor keep rows i j

def directedRootFactorAt (cutoff : ℕ) (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  let p := 2^i*5^j-1
  if Odd (i+j) then
    if p≤cutoff then
      if p.Prime then rootWeight rows p else 1
    else if permittedParent 1 ∅ p then terminalFactor p else 1
  else 1

/-- The root rectangle after excluding indices whose corresponding prime is absent. -/
def directedRootFilteredFactorAt (cutoff : ℕ) (keep : ℕ → Bool) (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  if keep (2^i*5^j-1) then directedRootFactorAt cutoff rows i j else 1

def directedRootRectangleSizedAt (iMax jCount cutoff : ℕ) (keep : ℕ → Bool) (rows : List ParentWeight) : ℚ :=
  ∏ i ∈ Finset.Icc 1 iMax, ∏ j ∈ Finset.range jCount, directedRootFilteredFactorAt cutoff keep rows i j

def directedRootRectangleAt (cutoff : ℕ) (keep : ℕ → Bool) (rows : List ParentWeight) : ℚ :=
  directedRootRectangleSizedAt 20 9 cutoff keep rows

variable {seeded : Finset ℕ} {allowed keep : ℕ → Bool} {rows : List ParentWeight}

private theorem rootWeight_nonneg (checked : seededProfileOK seeded allowed rows = true) (q : ℕ) : 0 ≤ rootWeight rows q :=
  mul_nonneg (by unfold abundance; positivity)
    (zero_le_one.trans (seededProfile_bounds checked q).1)

private theorem rootWeight_one (checked : seededProfileOK seeded allowed rows = true) {q : ℕ} (hq : 0 < q) : 1 ≤ rootWeight rows q := by
  have pos : (0 : ℚ) < q := by exact_mod_cast hq
  apply one_le_mul_of_one_le_of_one_le _ (seededProfile_bounds checked q).1
  unfold abundance
  exact (one_le_div pos).mpr (by linarith)

private theorem rootWeight_le (checked : seededProfileOK seeded allowed rows = true) {q : ℕ} (hq : 2 < q) : rootWeight rows q ≤ terminalFactor q := by
  rw [← charge_eq hq]
  exact mul_le_mul_of_nonneg_left (seededProfile_bounds checked q).2
    (by unfold abundance; positivity)

private theorem root_index_form {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (leaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∃ k j : ℕ, 1 ≤ k ∧ Odd (k+j) ∧ q+1 = 2^k*5^j := by
  obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1 ≠ 0) leaf
  refine ⟨k, j, ?_, ?_, he⟩
  · by_contra h
    have hk : k = 0 := by omega
    have ho := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have hf := Nat.odd_iff.mp ((by decide : Odd (5 : ℕ)).pow (n := j))
    simp only [hk, pow_zero, one_mul] at he
    omega
  · by_contra h
    have heven : Even (k+j) := Nat.not_odd_iff_even.mp h
    obtain ⟨m, hm⟩ := heven
    have modEq : q+1 ≡ 1 [MOD 3] := calc
      q+1 = 2^k*5^j := he
      _ ≡ 2^k*2^j [MOD 3] := (Nat.ModEq.refl _).mul ((by decide : 5 ≡ 2 [MOD 3]).pow j)
      _ = 2^(k+j) := (pow_add _ _ _).symm
      _ = (2^2)^m := by rw [hm, ← pow_mul]; congr 1; omega
      _ ≡ 1^m [MOD 3] := (by decide : 2^2 ≡ 1 [MOD 3]).pow m
      _ = 1 := one_pow m
    have d : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by change (q+1)%3=1%3 at modEq; omega)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp d).symm

private theorem rootFactor_one (checked : seededProfileOK seeded allowed rows = true) (k j : ℕ) : 1 ≤ directedRootFactor rows k j := by
  unfold directedRootFactor
  dsimp only
  split_ifs with ho hcut hp
  · exact rootWeight_one checked hp.pos
  · rfl
  · unfold terminalFactor
    have h : (1 : ℚ) < ↑(2^k*5^j-1 : ℕ) := by exact_mod_cast (by omega : 1 < 2^k*5^j-1)
    exact (one_le_div (by linarith)).mpr (by linarith)
  · rfl
  · rfl

private theorem rootWeight_le_factor (checked : seededProfileOK seeded allowed rows = true) {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) : rootWeight rows q ≤ directedRootFactor rows k j := by
  have ep : 2^k*5^j-1=q := by omega
  have allowed := permittedParent_of_prime (c:=1) (D:=∅) hq hq.not_dvd_one (by simp)
  simp only [directedRootFactor, ep, if_pos ho, if_pos hq, allowed, if_true]
  split
  · exact le_rfl
  · exact rootWeight_le checked (lt_of_le_of_ne hq.two_le hq2.symm)

private theorem filteredFactor_one (checked : seededProfileOK seeded allowed rows = true)
    (keep : ℕ → Bool) (k j : ℕ) : 1 ≤ directedRootFilteredFactor keep rows k j := by
  unfold directedRootFilteredFactor
  split
  · exact rootFactor_one checked k j
  · exact le_rfl

private theorem rootWeight_le_filtered (checked : seededProfileOK seeded allowed rows = true)
    {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (kept : keep q = true)
    (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) :
    rootWeight rows q ≤ directedRootFilteredFactor keep rows k j := by
  unfold directedRootFilteredFactor
  rw [show 2^k*5^j-1=q by omega, kept, if_pos rfl]
  exact rootWeight_le_factor checked hq hq2 ho he

private theorem rectangle_root_product {iMax jCount : ℕ} (factor : ℕ → ℕ → ℚ)
    (factor_ge : ∀ i j, 1 ≤ factor i j)
    (factor_cap : ∀ {q k j}, q.Prime → q ≠ 2 → keep q = true →
      Odd (k+j) → q+1=2^k*5^j → rootWeight rows q ≤ factor k j)
    (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ S, keep q = true)
    (index : ∀ q ∈ S, 1 ≤ K q ∧ K q ≤ iMax ∧ J q < jCount ∧
      Odd (K q + J q) ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight rows q ≤ ∏ i ∈ Finset.Icc 1 iMax, ∏ j ∈ Finset.range jCount, factor i j := by
  classical
  let key (q : ℕ) := (K q, J q)
  let F (x : ℕ × ℕ) := factor x.1 x.2
  have inj : ∀ q ∈ S, ∀ r ∈ S, key q = key r → q=r := by
    intro q hq r hr eq
    have hk : K q = K r := congrArg Prod.fst eq
    have hj : J q = J r := congrArg Prod.snd eq
    have e := (index q hq).2.2.2.2
    rw [hk, hj, ← (index r hr).2.2.2.2] at e
    omega
  have sub : S.image key ⊆ (Finset.Icc 1 iMax) ×ˢ (Finset.range jCount) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(index q hq).1, (index q hq).2.1⟩,
      Finset.mem_range.mpr (index q hq).2.2.1⟩
  calc
    _ ≤ ∏ q ∈ S, F (key q) := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => factor_cap (hp q hq).1 (hp q hq).2 (kept q hq)
        (index q hq).2.2.2.1 (index q hq).2.2.2.2)
    _ = ∏ x ∈ S.image key, F x := (Finset.prod_image inj).symm
    _ ≤ ∏ x ∈ (Finset.Icc 1 iMax) ×ˢ (Finset.range jCount), F x :=
      Finset.prod_le_prod_of_subset_of_one_le sub
        (fun x _ => zero_le_one.trans (factor_ge x.1 x.2)) (fun x _ _ => factor_ge x.1 x.2)
    _ = _ := Finset.prod_product _ _ F

private def fiberCap (iMax j : ℕ) : ℚ :=
  let u : ℕ := 2^iMax*5^j
  (u : ℚ)/((u : ℚ)-2)

private theorem large_first_index_product {iMax jCount : ℕ} (iMin : 2 ≤ iMax) (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, 2 < q)
    (index : ∀ q ∈ S, iMax < K q ∧ J q < jCount ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight rows q ≤ ∏ j ∈ Finset.range jCount, fiberCap iMax j := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range jCount) (g := J)
    (fun q hq => Finset.mem_range.mpr (index q hq).2.1) (rootWeight rows)]
  refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) ?_
  intro j _
  let T := S.filter fun q => J q = j
  have sub : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∏ q ∈ T, terminalFactor q := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le checked (hp q (sub hq)))
    _ ≤ fiberCap iMax j := by
      have hpow : 1 ≤ (5 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
      have htwo : 4 ≤ (2 : ℕ)^iMax := by exact (Nat.pow_le_pow_right (by decide : 0<2) iMin : (2:ℕ)^2≤2^iMax)
      have hu : 4 ≤ (2 : ℕ)^iMax*5^j := by simpa using Nat.mul_le_mul htwo hpow
      apply fiber_bound (u := 2^iMax*5^j) (by omega : 3≤2^iMax*5^j)
      intro q hq
      have eq := (Finset.mem_filter.mp hq).2
      obtain ⟨hk, _, he⟩ := index q (sub hq)
      refine ⟨K q - iMax, by omega, ?_⟩
      calc
        q+1 = 2^(K q)*5^j := eq ▸ he
        _ = 2^(K q-iMax)*(2^iMax*5^j) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega

def directedRootTailFactor (iMax jCount : ℕ) : ℚ :=
  (∏ j ∈ Finset.range jCount, fiberCap iMax j)*((5:ℚ)^jCount/((5:ℚ)^jCount-3))

private theorem product_non_three {iMax jCount : ℕ} (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount)
    (tail : ℚ) (caps : directedRootTailFactor iMax jCount≤tail) (factor : ℕ → ℕ → ℚ)
    (factor_ge : ∀ i j, 1 ≤ factor i j)
    (factor_cap : ∀ {q k j}, q.Prime → q ≠ 2 → keep q = true →
      Odd (k+j) → q+1=2^k*5^j → rootWeight rows q ≤ factor k j)
    (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ)
    (prime : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ S, keep q = true)
    (ne_three : ∀ q ∈ S, q ≠ 3)
    (leaf : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∏ q ∈ S, rootWeight rows q ≤ (∏ i ∈ Finset.Icc 1 iMax, ∏ j ∈ Finset.range jCount, factor i j)*tail := by
  classical
  choose! K J form using (fun q hq =>
    root_index_form (prime q hq).1 (prime q hq).2 (ne_three q hq) (leaf q hq))
  let C := S.filter fun q => J q < jCount
  let Z := S.filter fun q => ¬ J q < jCount
  let D := C.filter fun q => K q ≤ iMax
  let T := C.filter fun q => ¬ K q ≤ iMax
  have csub : C ⊆ S := Finset.filter_subset _ _
  have zsub : Z ⊆ S := Finset.filter_subset _ _
  have dsub : D ⊆ C := Finset.filter_subset _ _
  have tsub : T ⊆ C := Finset.filter_subset _ _
  have gt (q) (hq : q ∈ S) : 2 < q := by have := (prime q hq).1.two_le; have := (prime q hq).2; omega
  have rect := rectangle_root_product (iMax:=iMax) (jCount:=jCount) factor factor_ge factor_cap checked D K J (fun q hq => prime q (csub (dsub hq)))
    (fun q hq => kept q (csub (dsub hq))) (by
    intro q hq
    obtain ⟨hk, ho, he⟩ := form q (csub (dsub hq))
    exact ⟨hk, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (dsub hq)).2, ho, he⟩)
  have tailK := large_first_index_product (jCount:=jCount) iMin checked T K J (fun q hq => gt q (csub (tsub hq))) (by
    intro q hq
    exact ⟨lt_of_not_ge (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (tsub hq)).2,
      (form q (csub (tsub hq))).2.2⟩)
  have tailJ : ∏ q ∈ Z, rootWeight rows q ≤ (5:ℚ)^jCount/((5:ℚ)^jCount-3) := by
    refine (Finset.prod_le_prod (g := terminalFactor) (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le checked (gt q (zsub hq)))).trans ?_
    apply zleaf_bound (z := 5) (by decide) jCount jMin
    intro q hq
    obtain ⟨hk, _, he⟩ := form q (zsub hq)
    exact ⟨K q, J q, hk, le_of_not_gt (Finset.mem_filter.mp hq).2, he⟩
  have nn (U : Finset ℕ) : 0 ≤ ∏ q ∈ U, rootWeight rows q := Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q
  have rect_nn := (nn D).trans rect
  have cap_nn := (nn T).trans tailK
  calc
    _ = (∏ q ∈ C, rootWeight rows q)*(∏ q ∈ Z, rootWeight rows q) :=
      (Finset.prod_filter_mul_prod_filter_not S (fun q => J q < jCount) (rootWeight rows)).symm
    _ = ((∏ q ∈ D, rootWeight rows q)*(∏ q ∈ T, rootWeight rows q))*(∏ q ∈ Z, rootWeight rows q) := by
      rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q ≤ iMax) (rootWeight rows)]
    _ ≤ ((∏ i ∈ Finset.Icc 1 iMax, ∏ j ∈ Finset.range jCount, factor i j)*(∏ j ∈ Finset.range jCount, fiberCap iMax j))*((5:ℚ)^jCount/((5:ℚ)^jCount-3)) :=
      mul_le_mul (mul_le_mul rect tailK (nn T) rect_nn) tailJ (nn Z) (mul_nonneg rect_nn cap_nn)
    _ = (∏ i ∈ Finset.Icc 1 iMax, ∏ j ∈ Finset.range jCount, factor i j)*((∏ j ∈ Finset.range jCount, fiberCap iMax j)*((5:ℚ)^jCount/((5:ℚ)^jCount-3))) := mul_assoc _ _ _
    _ ≤ (∏ i ∈ Finset.Icc 1 iMax, ∏ j ∈ Finset.range jCount, factor i j)*tail := mul_le_mul_of_nonneg_left caps rect_nn

/-- A uniform certificate for every finite root set supported on two and five. -/
private theorem five_directed_root_product_bound_of_factors {iMax jCount : ℕ} (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount)
    (tail : ℚ) (caps : directedRootTailFactor iMax jCount≤tail) (factor : ℕ → ℕ → ℚ)
    (factor_ge : ∀ i j, 1 ≤ factor i j)
    (factor_cap : ∀ {q k j}, q.Prime → q ≠ 2 → keep q = true →
      Odd (k+j) → q+1=2^k*5^j → rootWeight rows q ≤ factor k j)
    (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ L, keep q = true)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*(∏ i ∈ Finset.Icc 1 iMax, ∏ j ∈ Finset.range jCount, factor i j)*tail := by
  classical
  let S := L.filter fun q => ¬q=3
  have sub : S ⊆ L := Finset.filter_subset _ _
  have rest := product_non_three iMin jMin tail caps factor factor_ge factor_cap checked S (fun q hq => prime q (sub hq)) (fun q hq => kept q (sub hq))
    (fun _ hq => (Finset.mem_filter.mp hq).2) (fun q hq => leaf q (sub hq))
  have three : ∏ q ∈ L.filter (fun q => q=3), rootWeight rows q ≤ (abundance 3*profileWeight rows 3) := by
    rw [Finset.filter_eq']
    split_ifs
    · rw [Finset.prod_singleton]
    · rw [Finset.prod_empty]
      exact rootWeight_one checked (by decide)
  calc
    _ = (∏ q ∈ L.filter (fun q => q=3), rootWeight rows q)*(∏ q ∈ S, rootWeight rows q) :=
      (Finset.prod_filter_mul_prod_filter_not L (fun q => q=3) (rootWeight rows)).symm
    _ ≤ (abundance 3*profileWeight rows 3)*((∏ i ∈ Finset.Icc 1 iMax, ∏ j ∈ Finset.range jCount, factor i j)*tail) :=
      mul_le_mul three rest (Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) (rootWeight_nonneg checked 3)
    _ = _ := by ring

theorem directedRootTailFactor_legacy_le : directedRootTailFactor 20 9 ≤ 1/(1-directedRootTailLoss) := by
  decide +kernel

theorem five_directed_root_product_bound
    (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ L, keep q = true)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*directedRootRectangle keep rows/(1-directedRootTailLoss) := by
  simpa only [directedRootRectangle,div_eq_mul_inv,one_div,one_mul] using
    five_directed_root_product_bound_of_factors (iMax:=20) (jCount:=9) (by decide) (by decide)
      (1/(1-directedRootTailLoss)) directedRootTailFactor_legacy_le (directedRootFilteredFactor keep rows)
    (filteredFactor_one checked keep)
    (fun hq hq2 hr ho he => rootWeight_le_filtered checked hq hq2 hr ho he) checked L prime kept leaf

theorem directed_root_filtered_factor_at_one {cutoff : ℕ} (minimumCutoff : 2≤cutoff)
    (checked : seededProfileOK seeded allowed rows = true) (filter : ℕ → Bool)
    (k j : ℕ) : 1 ≤ directedRootFilteredFactorAt cutoff filter rows k j := by
  unfold directedRootFilteredFactorAt directedRootFactorAt
  dsimp only
  split_ifs with retained ho hcut hp
  · exact rootWeight_one checked hp.pos
  · rfl
  · unfold terminalFactor
    have h : (1 : ℚ) < ↑(2^k*5^j-1 : ℕ) := by exact_mod_cast (by omega : 1<2^k*5^j-1)
    exact (one_le_div (by linarith)).mpr (by linarith)
  · rfl
  · rfl
  · rfl

theorem five_directed_root_product_bound_at_with_tail (iMax jCount cutoff : ℕ)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (minimumCutoff : 2≤cutoff)
    (tail : ℚ) (caps : directedRootTailFactor iMax jCount≤tail)
    (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ L, keep q = true)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*directedRootRectangleSizedAt iMax jCount cutoff keep rows*tail := by
  apply five_directed_root_product_bound_of_factors iMin jMin tail caps (directedRootFilteredFactorAt cutoff keep rows)
      _ _ checked L prime kept leaf
  · exact directed_root_filtered_factor_at_one minimumCutoff checked keep
  · intro q k j hq hq2 retained ho he
    have eq : 2^k*5^j-1=q := by omega
    have allowed := permittedParent_of_prime (c:=1) (D:=∅) hq hq.not_dvd_one (by simp)
    simp only [directedRootFilteredFactorAt, directedRootFactorAt, eq, retained, if_pos ho, if_pos hq, allowed, if_true]
    split
    · exact le_rfl
    · exact rootWeight_le checked (lt_of_le_of_ne hq.two_le hq2.symm)

theorem five_directed_root_product_bound_sized_at (iMax jCount cutoff : ℕ)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (minimumCutoff : 2≤cutoff)
    (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ L, keep q = true)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*directedRootRectangleSizedAt iMax jCount cutoff keep rows*directedRootTailFactor iMax jCount :=
  five_directed_root_product_bound_at_with_tail iMax jCount cutoff iMin jMin minimumCutoff
    (directedRootTailFactor iMax jCount) le_rfl checked L prime kept leaf

theorem five_directed_root_product_bound_at (cutoff : ℕ) (minimumCutoff : 2≤cutoff)
    (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ L, keep q = true)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*directedRootRectangleAt cutoff keep rows/(1-directedRootTailLoss) := by
  simpa only [directedRootRectangleAt,div_eq_mul_inv,one_div,one_mul] using
    five_directed_root_product_bound_at_with_tail 20 9 cutoff (by decide) (by decide) minimumCutoff
      (1/(1-directedRootTailLoss)) directedRootTailFactor_legacy_le checked L prime kept leaf

end Erdos1052.ForcedCore
