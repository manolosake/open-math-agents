import research.erdos1052.FiveKernelLeafBound

/-!
# Bounding the product over roots supported on two and five

A root other than three has odd total index, by reduction modulo three.
The finite rectangle uses the certified weights. The two parts of its
complement use @adammcarter's geometric and fiber bounds. The weight
profile and rectangle follow @MacChan1203's terminal-13 estimate.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private abbrev rootWeight (rows : List ParentWeight) (q : ℕ) : ℚ :=
  abundance q * profileWeight rows q

def fiveProfileRootFactor (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  let p := 2^i*5^j-1
  if Odd (i+j) then
    if p≤2000 then
      if p.Prime then rootWeight rows p else 1
    else if permittedParent 1 ∅ p then terminalFactor p else 1
  else 1

def fiveProfileRootRectangle (rows : List ParentWeight) : ℚ :=
  ∏ i ∈ Finset.Icc 1 14, ∏ j ∈ Finset.range 7, fiveProfileRootFactor rows i j

/-- The root rectangle after excluding indices whose corresponding prime is absent. -/
def fiveFilteredRootFactor (keep : ℕ → Bool) (rows : List ParentWeight) (i j : ℕ) : ℚ :=
  if keep (2^i*5^j-1) then fiveProfileRootFactor rows i j else 1

def fiveFilteredRootRectangle (keep : ℕ → Bool) (rows : List ParentWeight) : ℚ :=
  ∏ i ∈ Finset.Icc 1 14, ∏ j ∈ Finset.range 7, fiveFilteredRootFactor keep rows i j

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

private theorem rootFactor_one (checked : seededProfileOK seeded allowed rows = true) (k j : ℕ) : 1 ≤ fiveProfileRootFactor rows k j := by
  unfold fiveProfileRootFactor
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
    (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) : rootWeight rows q ≤ fiveProfileRootFactor rows k j := by
  have ep : 2^k*5^j-1=q := by omega
  have allowed := permittedParent_of_prime (c:=1) (D:=∅) hq hq.not_dvd_one (by simp)
  simp only [fiveProfileRootFactor, ep, if_pos ho, if_pos hq, allowed, if_true]
  split
  · exact le_rfl
  · exact rootWeight_le checked (lt_of_le_of_ne hq.two_le hq2.symm)

private theorem filteredFactor_one (checked : seededProfileOK seeded allowed rows = true)
    (keep : ℕ → Bool) (k j : ℕ) : 1 ≤ fiveFilteredRootFactor keep rows k j := by
  unfold fiveFilteredRootFactor
  split
  · exact rootFactor_one checked k j
  · exact le_rfl

private theorem rootWeight_le_filtered (checked : seededProfileOK seeded allowed rows = true)
    {q k j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (kept : keep q = true)
    (ho : Odd (k+j)) (he : q+1 = 2^k*5^j) :
    rootWeight rows q ≤ fiveFilteredRootFactor keep rows k j := by
  unfold fiveFilteredRootFactor
  rw [show 2^k*5^j-1=q by omega, kept, if_pos rfl]
  exact rootWeight_le_factor checked hq hq2 ho he

private theorem rectangle_root_product (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ S, keep q = true)
    (index : ∀ q ∈ S, 1 ≤ K q ∧ K q ≤ 14 ∧ J q < 7 ∧
      Odd (K q + J q) ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight rows q ≤ fiveFilteredRootRectangle keep rows := by
  classical
  let key (q : ℕ) := (K q, J q)
  let F (x : ℕ × ℕ) := fiveFilteredRootFactor keep rows x.1 x.2
  have inj : ∀ q ∈ S, ∀ r ∈ S, key q = key r → q=r := by
    intro q hq r hr eq
    have hk : K q = K r := congrArg Prod.fst eq
    have hj : J q = J r := congrArg Prod.snd eq
    have e := (index q hq).2.2.2.2
    rw [hk, hj, ← (index r hr).2.2.2.2] at e
    omega
  have sub : S.image key ⊆ (Finset.Icc 1 14) ×ˢ (Finset.range 7) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(index q hq).1, (index q hq).2.1⟩,
      Finset.mem_range.mpr (index q hq).2.2.1⟩
  calc
    _ ≤ ∏ q ∈ S, F (key q) := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le_filtered checked (hp q hq).1 (hp q hq).2 (kept q hq)
        (index q hq).2.2.2.1 (index q hq).2.2.2.2)
    _ = ∏ x ∈ S.image key, F x := (Finset.prod_image inj).symm
    _ ≤ ∏ x ∈ (Finset.Icc 1 14) ×ˢ (Finset.range 7), F x :=
      Finset.prod_le_prod_of_subset_of_one_le sub
        (fun x _ => zero_le_one.trans (filteredFactor_one checked keep x.1 x.2)) (fun x _ _ => filteredFactor_one checked keep x.1 x.2)
    _ = _ := Finset.prod_product _ _ F

private def fiberCap (j : ℕ) : ℚ :=
  let u : ℕ := 2^14*5^j
  (u : ℚ)/((u : ℚ)-2)

private theorem large_first_index_product (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ) (K J : ℕ → ℕ)
    (hp : ∀ q ∈ S, 2 < q)
    (index : ∀ q ∈ S, 14 < K q ∧ J q < 7 ∧ q+1=2^(K q)*5^(J q)) :
    ∏ q ∈ S, rootWeight rows q ≤ ∏ j ∈ Finset.range 7, fiberCap j := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range 7) (g := J)
    (fun q hq => Finset.mem_range.mpr (index q hq).2.1) (rootWeight rows)]
  refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) ?_
  intro j _
  let T := S.filter fun q => J q = j
  have sub : T ⊆ S := Finset.filter_subset _ _
  calc
    _ ≤ ∏ q ∈ T, terminalFactor q := Finset.prod_le_prod (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le checked (hp q (sub hq)))
    _ ≤ fiberCap j := by
      have hpow : 1 ≤ (5 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
      apply fiber_bound (u := 2^14*5^j) (by omega)
      intro q hq
      have eq := (Finset.mem_filter.mp hq).2
      obtain ⟨hk, _, he⟩ := index q (sub hq)
      refine ⟨K q - 14, by omega, ?_⟩
      calc
        q+1 = 2^(K q)*5^j := eq ▸ he
        _ = 2^(K q-14)*(2^14*5^j) := by
          rw [← mul_assoc, ← pow_add]
          congr 2
          omega

private theorem product_non_three (checked : seededProfileOK seeded allowed rows = true) (S : Finset ℕ)
    (prime : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ S, keep q = true)
    (ne_three : ∀ q ∈ S, q ≠ 3)
    (leaf : ∀ q ∈ S, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    ∏ q ∈ S, rootWeight rows q ≤ fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss) := by
  classical
  choose! K J form using (fun q hq =>
    root_index_form (prime q hq).1 (prime q hq).2 (ne_three q hq) (leaf q hq))
  let C := S.filter fun q => J q < 7
  let Z := S.filter fun q => ¬ J q < 7
  let D := C.filter fun q => K q ≤ 14
  let T := C.filter fun q => ¬ K q ≤ 14
  have csub : C ⊆ S := Finset.filter_subset _ _
  have zsub : Z ⊆ S := Finset.filter_subset _ _
  have dsub : D ⊆ C := Finset.filter_subset _ _
  have tsub : T ⊆ C := Finset.filter_subset _ _
  have gt (q) (hq : q ∈ S) : 2 < q := by have := (prime q hq).1.two_le; have := (prime q hq).2; omega
  have rect := rectangle_root_product checked D K J (fun q hq => prime q (csub (dsub hq)))
    (fun q hq => kept q (csub (dsub hq))) (by
    intro q hq
    obtain ⟨hk, ho, he⟩ := form q (csub (dsub hq))
    exact ⟨hk, (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (dsub hq)).2, ho, he⟩)
  have tailK := large_first_index_product checked T K J (fun q hq => gt q (csub (tsub hq))) (by
    intro q hq
    exact ⟨lt_of_not_ge (Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp (tsub hq)).2,
      (form q (csub (tsub hq))).2.2⟩)
  have tailJ : ∏ q ∈ Z, rootWeight rows q ≤ (5:ℚ)^7/((5:ℚ)^7-3) := by
    refine (Finset.prod_le_prod (g := terminalFactor) (fun q _ => rootWeight_nonneg checked q)
      (fun q hq => rootWeight_le checked (gt q (zsub hq)))).trans ?_
    apply zleaf_bound (z := 5) (by decide) 7 (by decide)
    intro q hq
    obtain ⟨hk, _, he⟩ := form q (zsub hq)
    exact ⟨K q, J q, hk, le_of_not_gt (Finset.mem_filter.mp hq).2, he⟩
  have nn (U : Finset ℕ) : 0 ≤ ∏ q ∈ U, rootWeight rows q := Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q
  have rect_nn := (nn D).trans rect
  have cap_nn := (nn T).trans tailK
  have caps : (∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3)) ≤
      1/(1-fiveRootTailLoss) := by decide +kernel
  calc
    _ = (∏ q ∈ C, rootWeight rows q)*(∏ q ∈ Z, rootWeight rows q) :=
      (Finset.prod_filter_mul_prod_filter_not S (fun q => J q < 7) (rootWeight rows)).symm
    _ = ((∏ q ∈ D, rootWeight rows q)*(∏ q ∈ T, rootWeight rows q))*(∏ q ∈ Z, rootWeight rows q) := by
      rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q ≤ 14) (rootWeight rows)]
    _ ≤ (fiveFilteredRootRectangle keep rows*(∏ j ∈ Finset.range 7, fiberCap j))*((5:ℚ)^7/((5:ℚ)^7-3)) :=
      mul_le_mul (mul_le_mul rect tailK (nn T) rect_nn) tailJ (nn Z) (mul_nonneg rect_nn cap_nn)
    _ = fiveFilteredRootRectangle keep rows*((∏ j ∈ Finset.range 7, fiberCap j)*((5:ℚ)^7/((5:ℚ)^7-3))) := mul_assoc _ _ _
    _ ≤ fiveFilteredRootRectangle keep rows*(1/(1-fiveRootTailLoss)) := mul_le_mul_of_nonneg_left caps rect_nn
    _ = _ := by ring

/-- A uniform certificate for every finite root set supported on two and five. -/
theorem five_filtered_seeded_root_product_bound (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (kept : ∀ q ∈ L, keep q = true)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss) := by
  classical
  let S := L.filter fun q => ¬q=3
  have sub : S ⊆ L := Finset.filter_subset _ _
  have rest := product_non_three checked S (fun q hq => prime q (sub hq)) (fun q hq => kept q (sub hq))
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
    _ ≤ (abundance 3*profileWeight rows 3)*(fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss)) :=
      mul_le_mul three rest (Finset.prod_nonneg fun q _ => rootWeight_nonneg checked q) (rootWeight_nonneg checked 3)
    _ = _ := by ring

theorem five_seeded_root_product_bound (checked : seededProfileOK seeded allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*fiveProfileRootRectangle rows/(1-fiveRootTailLoss) := by
  simpa only [fiveFilteredRootRectangle, fiveFilteredRootFactor, if_true, fiveProfileRootRectangle]
    using five_filtered_seeded_root_product_bound (keep := fun _ => true) checked L prime
      (fun _ _ => rfl) leaf

/-- A uniform certificate for every finite root set supported on two and five. -/
theorem five_profile_root_product_bound (checked : fiveProfileOK allowed rows = true) (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight rows q) ≤
      (abundance 3*profileWeight rows 3)*fiveProfileRootRectangle rows/(1-fiveRootTailLoss) :=
  five_seeded_root_product_bound (seeded := {13}) checked L prime leaf

/-- A uniform certificate for every finite root set supported on two and five. -/
theorem five_kernel_root_product_bound (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (leaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) :
    (∏ q ∈ L, abundance q*profileWeight fiveLargeSourceRows q) ≤
      (4/3 : ℚ)*(5001/4999)*fiveRootRectangle/(1-fiveRootTailLoss) := by
  have h := five_profile_root_product_bound five_large_source_profile_checked L prime leaf
  have three : abundance 3*profileWeight fiveLargeSourceRows 3 = (4/3 : ℚ)*(5001/4999) := by decide +kernel
  have rectangle : fiveProfileRootRectangle fiveLargeSourceRows ≤ fiveRootRectangle := by
    unfold fiveProfileRootRectangle fiveRootRectangle
    apply Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ =>
      zero_le_one.trans (rootFactor_one (seeded := {13}) five_large_source_profile_checked i j))
    intro i _
    apply Finset.prod_le_prod (fun j _ => zero_le_one.trans (rootFactor_one (seeded := {13}) five_large_source_profile_checked i j))
    intro j _
    unfold fiveProfileRootFactor fiveRootFactor
    dsimp only
    split_ifs <;> try exact le_rfl
    unfold terminalFactor
    have ht : (1:ℚ) < ↑(2^i*5^j-1 : ℕ) := by exact_mod_cast (by omega : 1 < 2^i*5^j-1)
    exact (one_le_div (by linarith)).mpr (by linarith)
  rw [three] at h
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left rectangle (by norm_num))
    (by decide +kernel))

end Erdos1052.ForcedCore
