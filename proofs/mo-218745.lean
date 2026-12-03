import OMAStatements.S_mo_218745

/-!
# Density one for nonsquare elliptic discriminants

We count rational isomorphism classes using their primitive short models.
On the height-n⁶ box the square-discriminant fibers are lattice ellipses.
A short chord occurs at most once in each first quadrant. This bounds the
exceptional count by 66n⁴. Fourth-power-free positive A alone give at least
n⁵/2 primitive models. Adjacent boxes sandwich every integer height.
-/

private def OnDiscriminantEllipse (C x y : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 432*x^2 + y^2 = C

private theorem ellipse_decreases {C x y X Y : ℤ}
    (hp : OnDiscriminantEllipse C x y) (hq : OnDiscriminantEllipse C X Y)
    (hx : x < X) : Y < y := by
  by_contra! h
  have a := sq_lt_sq' (show -X < x by have := hp.1; omega) hx
  have b := sq_le_sq' (show -Y ≤ y by have := hp.2.1; omega) h
  linarith only [hp.2.2, hq.2.2,a,b]

/-- A chord directed downwards and rightwards has at most one starting point in
the first quadrant of this ellipse. Expanding its squared norm gives a line
of positive slope, whereas the first quadrant of the ellipse is decreasing. -/
private theorem ellipse_chord_unique {C x y X Y h k : ℤ}
    (hpos : 0 < h) (kpos : 0 < k)
    (hp : OnDiscriminantEllipse C x y) (hq : OnDiscriminantEllipse C X Y)
    (hp' : OnDiscriminantEllipse C (x+h) (y-k))
    (hq' : OnDiscriminantEllipse C (X+h) (Y-k)) : x = X := by
  have eq : 432*h*(x-X) = k*(y-Y) := by nlinarith only [hp.2.2,hq.2.2,hp'.2.2,hq'.2.2]
  have pos : 0 < 432*h := by omega
  rcases lt_trichotomy x X with lt|eqx|gt
  · have dy := ellipse_decreases hp hq lt
    have l := mul_neg_of_pos_of_neg pos (show x-X<0 by omega)
    have r := mul_pos kpos (show 0<y-Y by omega)
    omega
  · exact eqx
  · have dy := ellipse_decreases hq hp gt
    have l := mul_pos pos (show 0<x-X by omega)
    have r := mul_neg_of_pos_of_neg kpos (show y-Y<0 by omega)
    omega

/-- Partition first-quadrant points by the diagonal coordinate x+V-y.
Each occupied block contributes one representative. The other points have
pairwise distinct short chord vectors. -/
private theorem ellipse_point_count (s : Finset ℤ) (y : ℤ → ℤ) {C U V K : ℤ}
    (hk : 0 < K)
    (hs : ∀ x ∈ s, OnDiscriminantEllipse C x (y x) ∧ x ≤ U ∧ y x ≤ V) :
    s.card ≤ ((U+V)/K+1).toNat + K.toNat^2 := by
  classical
  let t (x : ℤ) := x+V-y x
  let block (x : ℤ) := t x / K
  let fiber (j : ℤ) := s.filter (fun x => block x = j)
  let rep (j : ℤ) := if h : (fiber j).Nonempty then (fiber j).min' h else 0
  have representative {x : ℤ} (hx : x ∈ s) :
      rep (block x) ∈ s ∧ block (rep (block x)) = block x ∧ rep (block x) ≤ x := by
    have hx' : x ∈ fiber (block x) := Finset.mem_filter.mpr ⟨hx,rfl⟩
    have hn : (fiber (block x)).Nonempty := ⟨x,hx'⟩
    have hr := (Finset.mem_filter.mp ((fiber (block x)).min'_mem hn))
    simpa only [rep,dif_pos hn] using And.intro hr.1 (And.intro hr.2 ((fiber (block x)).min'_le _ hx'))
  let key (x : ℤ) : ℤ ⊕ (ℤ × ℤ) :=
    if x = rep (block x) then .inl (block x)
    else .inr (x-rep (block x), y (rep (block x))-y x)
  let bins := Finset.Icc (0:ℤ) ((U+V)/K)
  let short := Finset.Icc (0:ℤ) (K-1)
  have inBins {x : ℤ} (hx : x ∈ s) : block x ∈ bins := by
    obtain ⟨on,ux,vy⟩ := hs x hx
    apply Finset.mem_Icc.mpr
    constructor
    · exact Int.ediv_nonneg (by dsimp [t]; linarith only [on.1,vy]) hk.le
    · exact Int.ediv_le_ediv hk (by dsimp [t]; linarith only [ux,on.2.1])
  have inShort {x : ℤ} (hx : x ∈ s) (ne : x ≠ rep (block x)) :
      (x-rep (block x), y (rep (block x))-y x) ∈ short ×ˢ short := by
    let r := rep (block x)
    obtain ⟨hrs,same,le⟩ := representative hx
    have lt : r < x := lt_of_le_of_ne le (Ne.symm ne)
    have dy : y x < y r := ellipse_decreases (hs _ hrs).1 (hs _ hx).1 lt
    have ed : t r / K = t x / K := same
    have d : t x - t r < K := by
      have a := Int.emod_add_mul_ediv (t r) K
      have b := Int.emod_add_mul_ediv (t x) K
      rw [ed] at a
      have lr := Int.emod_nonneg (t r) (ne_of_gt hk)
      have ux := Int.emod_lt_of_pos (t x) hk
      omega
    change (x-r,y r-y x) ∈ short ×ˢ short
    simp only [Finset.mem_product,short,Finset.mem_Icc]
    dsimp [t] at d
    omega
  have maps : Set.MapsTo key (s : Set ℤ) (bins.disjSum (short ×ˢ short)) := by
    intro x hx
    dsimp only [key]
    split_ifs with he
    · exact Finset.inl_mem_disjSum.mpr (inBins hx)
    · exact Finset.inr_mem_disjSum.mpr (inShort hx he)
  have inj : (s : Set ℤ).InjOn key := by
    intro x hx X hX e
    dsimp only [key] at e
    split_ifs at e with ex eX eX
    · have j : block x = block X := Sum.inl.inj e
      exact ex.trans ((congrArg rep j).trans eX.symm)
    · have v := Sum.inr.inj e
      have dx := congrArg Prod.fst v
      have dy := congrArg Prod.snd v
      dsimp only at dx dy
      let r := rep (block x)
      let R := rep (block X)
      obtain ⟨hr,_,lr⟩ := representative hx
      obtain ⟨hR,_,_⟩ := representative hX
      have h : 0 < x-r := by change 0 < x-rep (block x); omega
      have k : 0 < y r-y x := by
        exact sub_pos.mpr (ellipse_decreases (hs _ hr).1 (hs _ hx).1 (lt_of_le_of_ne lr (Ne.symm ex)))
      have onx : OnDiscriminantEllipse C (r+(x-r)) (y r-(y r-y x)) := by
        simpa using (hs x hx).1
      have onX : OnDiscriminantEllipse C (R+(x-r)) (y R-(y r-y x)) := by
        have ax : R+(x-r) = X := by dsimp [r,R]; omega
        have ay : y R-(y r-y x) = y X := by dsimp [r,R]; omega
        simpa only [ax,ay] using (hs X hX).1
      have u : r = R := ellipse_chord_unique h k (hs _ hr).1 (hs _ hR).1 onx onX
      dsimp [r,R] at u
      omega
  have hcard := Finset.card_le_card_of_injOn key maps inj
  simpa [bins,short,Finset.card_disjSum,Finset.card_product,Int.card_Icc,pow_two] using hcard


open OMA.S_mo_218745

private noncomputable def models (n : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc (-(n:ℤ)^2) ((n:ℤ)^2)) ×ˢ
      (Finset.Icc (-(n:ℤ)^3) ((n:ℤ)^3))).filter
    (fun v => discriminant v.1 v.2 ≠ 0 ∧ primitiveModel v)



private noncomputable def rootOfSquare (D : ℤ) : ℤ := by
  classical
  exact if h : ∃ u : ℤ, 0 ≤ u ∧ u^2 = D then Classical.choose h else 0

private theorem rootOfSquare_spec {D : ℤ} (sq : IsSquare D) :
    0 ≤ rootOfSquare D ∧ (rootOfSquare D)^2 = D := by
  obtain ⟨z,hz⟩ := sq
  have ex : ∃ u : ℤ, 0 ≤ u ∧ u^2=D :=
    ⟨|z|,abs_nonneg _,by rw [sq_abs,hz,pow_two]⟩
  simpa only [rootOfSquare,dif_pos ex] using Classical.choose_spec ex

private noncomputable def squareBs (a : ℤ) (n : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (0:ℤ) ((n:ℤ)^3)).filter (fun b => IsSquare (discriminant a b))

private theorem nonnegative_square_count {n : ℕ} (hn : 1 ≤ n) {a : ℤ}
    (ha : |a| ≤ (n:ℤ)^2) : (squareBs a n).card ≤ 10*n^2+1 := by
  classical
  have nz : (0:ℤ) < n := by exact_mod_cast hn
  have ac : -a^3 ≤ (n:ℤ)^6 := by
    calc -a^3 ≤ |a^3| := neg_le_abs _
         _ = |a|^3 := abs_pow _ _
         _ ≤ ((n:ℤ)^2)^3 := by gcongr
         _ = _ := by ring
  let y (b : ℤ) := rootOfSquare (discriminant a b)
  have points (b : ℤ) (hb : b ∈ squareBs a n) :
      OnDiscriminantEllipse (-64*a^3) b (y b) ∧ b ≤ (n:ℤ)^3 ∧ y b ≤ 8*(n:ℤ)^3 := by
    obtain ⟨bounds,sq⟩ := Finset.mem_filter.mp hb
    obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp bounds
    obtain ⟨ly,eq⟩ := rootOfSquare_spec sq
    change 0 ≤ y b at ly
    change (y b)^2 = -16*(4*a^3+27*b^2) at eq
    refine ⟨⟨lb,ly,by linarith only [eq]⟩,ub,?_⟩
    by_contra! lt
    have vpos : 0 ≤ 8*(n:ℤ)^3 := by positivity
    have sqLt := sq_lt_sq' (show -(y b) < 8*(n:ℤ)^3 by omega) lt
    nlinarith only [ac,eq,sqLt,sq_nonneg b]
  have cnt := ellipse_point_count (squareBs a n) y nz points
  have divEq : ((n:ℤ)^3+8*(n:ℤ)^3)/(n:ℤ) = 9*(n:ℤ)^2 := by
    rw [show (n:ℤ)^3+8*(n:ℤ)^3 = (9*(n:ℤ)^2)*(n:ℤ) by ring,Int.mul_ediv_cancel _ nz.ne']
  rw [divEq] at cnt
  have coe : 9*(n:ℤ)^2+1 = ((9*n^2+1:ℕ):ℤ) := by norm_cast
  rw [coe] at cnt
  simp only [Int.toNat_natCast] at cnt
  omega

private noncomputable def squareRows (a : ℤ) (n : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(n:ℤ)^3) ((n:ℤ)^3)).filter (fun b => IsSquare (discriminant a b))

private theorem signed_square_count {n : ℕ} (hn : 1 ≤ n) {a : ℤ}
    (ha : |a| ≤ (n:ℤ)^2) : (squareRows a n).card ≤ 2*(10*n^2+1) := by
  classical
  let pos := squareBs a n
  have cover : squareRows a n ⊆ pos ∪ pos.image Neg.neg := by
    intro b hb
    obtain ⟨bounds,sq⟩ := Finset.mem_filter.mp hb
    obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp bounds
    by_cases p : 0 ≤ b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p,ub⟩,sq⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨-b,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,neg_neg b⟩
      simpa [discriminant] using sq
  have npos : pos.card ≤ 10*n^2+1 := nonnegative_square_count hn ha
  calc
    (squareRows a n).card ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ pos.card+pos.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ _ := by omega

private noncomputable def exceptional (n : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (models n).filter (fun v => IsSquare (discriminant v.1 v.2))

private theorem few_exceptional {n : ℕ} (hn : 1 ≤ n) : (exceptional n).card ≤ 66*n^4 := by
  classical
  let A := Finset.Icc (-(n:ℤ)^2) ((n:ℤ)^2)
  let row (a:ℤ) := (squareRows a n).image (fun b => (a,b))
  have covered : exceptional n ⊆ A.biUnion row := by
    rintro ⟨a,b⟩ h
    obtain ⟨hmodel,sq⟩ := Finset.mem_filter.mp h
    obtain ⟨box,_⟩ := Finset.mem_filter.mp hmodel
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp box
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,sq⟩,rfl⟩⟩
  have bound (a:ℤ) (ha : a ∈ A) : (row a).card ≤ 2*(10*n^2+1) := by
    obtain ⟨la,ua⟩ := Finset.mem_Icc.mp ha
    exact Finset.card_image_le.trans (signed_square_count hn (abs_le.mpr ⟨la,ua⟩))
  have cardA : A.card = 2*n^2+1 := by
    rw [show A = Finset.Icc (-(n:ℤ)^2) ((n:ℤ)^2) by rfl,Int.card_Icc]
    have h : (n:ℤ)^2+1- -(n:ℤ)^2 = ((2*n^2+1:ℕ):ℤ) := by push_cast; ring
    rw [h,Int.toNat_natCast]
  calc
    (exceptional n).card ≤ _ := Finset.card_le_card covered
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ A, 2*(10*n^2+1) := Finset.sum_le_sum bound
    _ = (2*n^2+1)*(2*(10*n^2+1)) := by simp [cardA]
    _ ≤ (3*n^2)*(22*n^2) := by
      have h : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring



/-- A disjoint budget for fourth-power divisibility, with integer rounding. -/
private theorem fourth_power_budget (m i : ℕ) :
    2*(m/(i+2)^4) + m/(i+2) ≤ m/(i+1) := by
  let t := m/(i+2)^4
  let q := m/(i+2)
  have ht : t*(i+2)^4 ≤ m := Nat.div_mul_le_self _ _
  have hq : q*(i+2) ≤ m := Nat.div_mul_le_self _ _
  have divisor : 2*(i+1)*(i+2) ≤ (i+2)^4 := by
    nlinarith only [Nat.zero_le (i^4), Nat.zero_le (i^3), Nat.zero_le (i^2), Nat.zero_le i]
  have h : 2*t*(i+1) ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < i+2)).2
    calc
      2*t*(i+1)*(i+2) = t*(2*(i+1)*(i+2)) := by ring
      _ ≤ t*(i+2)^4 := Nat.mul_le_mul_left t divisor
      _ ≤ m := ht
  apply (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).2
  change (2*t+q)*(i+1) ≤ m
  nlinarith only [h,hq]

private theorem fourth_power_sum (m k : ℕ) :
    2*(∑ i ∈ Finset.range k, m/(i+2)^4) + m/(k+1) ≤ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := fourth_power_budget m k
    change 2 * ((∑ i ∈ Finset.range k, m/(i+2)^4) + m/(k+2)^4) + m/(k+2) ≤ m
    omega

private noncomputable def fourthFree (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 m).filter (fun a => ∀ d : ℕ, 2 ≤ d → ¬ d^4 ∣ a)

private theorem many_fourth_free (m : ℕ) : m ≤ 2*(fourthFree m).card := by
  classical
  let multiples (i : ℕ) := (Finset.Icc 1 (m/(i+2)^4)).image (fun j => (i+2)^4*j)
  have cover : Finset.Icc 1 m ⊆ fourthFree m ∪ (Finset.range m).biUnion multiples := by
    intro a ha
    by_cases h : ∀ d : ℕ, 2 ≤ d → ¬ d^4 ∣ a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,h⟩)
    · push Not at h
      obtain ⟨d,hd,j,ej⟩ := h
      obtain ⟨la,ua⟩ := Finset.mem_Icc.mp ha
      have lj : 0 < j := by
        by_contra! hh
        have zj : j = 0 := by omega
        rw [zj,Nat.mul_zero] at ej
        omega
      have ld : d ≤ d^4 := by simpa using (Nat.pow_le_pow_right (show 0<d by omega) (by omega : 1≤4))
      have le : d^4 ≤ a := by rw [ej]; exact Nat.le_mul_of_pos_right _ lj
      let i := d-2
      have eid : i+2 = d := by dsimp [i]; omega
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨i,Finset.mem_range.mpr (by dsimp [i]; omega),?_⟩
      apply Finset.mem_image.mpr
      refine ⟨j,Finset.mem_Icc.mpr ⟨lj,?_⟩,?_⟩
      · rw [eid]; apply (Nat.le_div_iff_mul_le (by positivity : 0<d^4)).2
        simpa only [Nat.mul_comm j] using (ej ▸ ua : d^4*j ≤ m)
      · simpa only [eid] using ej.symm
  have sizes (i : ℕ) : (multiples i).card ≤ m/(i+2)^4 := by
    exact (Finset.card_image_le).trans_eq (by simp [Nat.card_Icc])
  have count : m ≤ (fourthFree m).card + ∑ i ∈ Finset.range m, m/(i+2)^4 := by
    calc
      m = (Finset.Icc 1 m).card := by simp [Nat.card_Icc]
      _ ≤ _ := Finset.card_le_card cover
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => sizes i))) _
  have budget : 2*(∑ i ∈ Finset.range m, m/(i+2)^4) ≤ m := (Nat.le_add_right _ _).trans (fourth_power_sum m m)
  omega

private theorem many_models (n : ℕ) : n^5 ≤ 2*(models n).card := by
  classical
  let pairs := fourthFree (n^2) ×ˢ Finset.Icc 1 (n^3)
  let f (v : ℕ × ℕ) : ℤ × ℤ := (v.1, v.2)
  have maps : Set.MapsTo f (pairs : Set (ℕ × ℕ)) (models n) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    obtain ⟨ha,free⟩ := Finset.mem_filter.mp ha
    obtain ⟨la,ua⟩ := Finset.mem_Icc.mp ha
    obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hb
    have za : (0:ℤ) < a := by exact_mod_cast la
    have zb : (0:ℤ) < b := by exact_mod_cast lb
    have uA : (a:ℤ) ≤ (n:ℤ)^2 := by exact_mod_cast ua
    have uB : (b:ℤ) ≤ (n:ℤ)^3 := by exact_mod_cast ub
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,uA⟩,Finset.mem_Icc.mpr ⟨?_,uB⟩⟩,?_,?_⟩
    · exact (neg_nonpos.mpr (sq_nonneg (n:ℤ))).trans za.le
    · exact (neg_nonpos.mpr (show 0 ≤ (n:ℤ)^3 by positivity)).trans zb.le
    · change -16*(4*(a:ℤ)^3+27*(b:ℤ)^2) ≠ 0
      have pos : 0 < 4*(a:ℤ)^3+27*(b:ℤ)^2 := by positivity
      omega
    · intro p hp both
      apply free p hp.two_le
      have dv : (p:ℤ)^4 ∣ (a:ℤ) := both.1
      exact_mod_cast dv
  have inj : (pairs : Set (ℕ × ℕ)).InjOn f := by
    rintro ⟨a,b⟩ _ ⟨c,d⟩ _ eq
    simpa [f] using eq
  have le := Finset.card_le_card_of_injOn f maps inj
  have mult : (fourthFree (n^2)).card*n^3 ≤ (models n).card := by simpa [pairs,Nat.card_Icc] using le
  calc n^5 = n^2*n^3 := by ring
       _ ≤ (2*(fourthFree (n^2)).card)*n^3 := Nat.mul_le_mul_right _ (many_fourth_free _)
       _ ≤ 2*(models n).card := by nlinarith only [mult]


open Filter Topology

private theorem height_comparison (H : ℕ) :
    models (Nat.nthRoot 6 H) ⊆ heightModels H ∧ heightModels H ⊆ models (Nat.nthRoot 6 H+1) := by
  classical
  let n := Nat.nthRoot 6 H
  have lo : n^6 ≤ H := Nat.pow_nthRoot_le (.inl (by decide))
  have hi : H < (n+1)^6 := Nat.lt_pow_nthRoot_add_one (by decide) H
  have a : n^2 ≤ Nat.nthRoot 3 H := (Nat.le_nthRoot_iff (by decide)).mpr (by simpa [←pow_mul] using lo)
  have b : n^3 ≤ Nat.nthRoot 2 H := (Nat.le_nthRoot_iff (by decide)).mpr (by simpa [←pow_mul] using lo)
  have c : Nat.nthRoot 3 H ≤ (n+1)^2 := ((Nat.nthRoot_lt_iff (by decide)).mpr (by simpa [←pow_mul] using hi)).le
  have d : Nat.nthRoot 2 H ≤ (n+1)^3 := ((Nat.nthRoot_lt_iff (by decide)).mpr (by simpa [←pow_mul] using hi)).le
  have aa : (n:ℤ)^2 ≤ (Nat.nthRoot 3 H:ℤ) := by exact_mod_cast a
  have bb : (n:ℤ)^3 ≤ (Nat.nthRoot 2 H:ℤ) := by exact_mod_cast b
  have cc : (Nat.nthRoot 3 H:ℤ) ≤ ((n+1:ℕ):ℤ)^2 := by exact_mod_cast c
  have dd : (Nat.nthRoot 2 H:ℤ) ≤ ((n+1:ℕ):ℤ)^3 := by exact_mod_cast d
  constructor <;> intro v hv <;>
    obtain ⟨inside,elig⟩ := Finset.mem_filter.mp hv <;>
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp inside <;>
    obtain ⟨la,ua⟩ := Finset.mem_Icc.mp ha <;>
    obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hb <;>
    apply Finset.mem_filter.mpr <;>
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩, Finset.mem_Icc.mpr ⟨?_,?_⟩⟩,elig⟩
  · exact (neg_le_neg aa).trans la
  · exact ua.trans aa
  · exact (neg_le_neg bb).trans lb
  · exact ub.trans bb
  · exact (neg_le_neg cc).trans la
  · exact ua.trans cc
  · exact (neg_le_neg dd).trans lb
  · exact ub.trans dd

private noncomputable def exceptionalHeight (H : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (heightModels H).filter (fun v => IsSquare (discriminant v.1 v.2))

private theorem height_estimates (H : ℕ) (h : 1 ≤ Nat.nthRoot 6 H) :
    (Nat.nthRoot 6 H)^5 ≤ 2*(heightModels H).card ∧
      (exceptionalHeight H).card ≤ 1056*(Nat.nthRoot 6 H)^4 := by
  classical
  let n := Nat.nthRoot 6 H
  obtain ⟨lower,upper⟩ := height_comparison H
  constructor
  · exact (many_models _).trans (Nat.mul_le_mul_left _ (Finset.card_le_card lower))
  · have sub : exceptionalHeight H ⊆ exceptional (n+1) := by
      intro v hv
      obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨upper hm,hs⟩
    calc
      (exceptionalHeight H).card ≤ _ := Finset.card_le_card sub
      _ ≤ 66*(n+1)^4 := few_exceptional (by omega)
      _ ≤ 66*(2*n)^4 := by
        have le : n+1 ≤ 2*n := by dsimp [n]; omega
        gcongr
      _ = 1056*n^4 := by ring

private theorem exceptional_fraction (H : ℕ) (h : 1 ≤ Nat.nthRoot 6 H) :
    ((exceptionalHeight H).card:ℝ) / (heightModels H).card ≤ 2112/(Nat.nthRoot 6 H:ℝ) := by
  let n := Nat.nthRoot 6 H
  obtain ⟨lower,upper⟩ := height_estimates H h
  have lo : (n:ℝ)^5 ≤ 2*((heightModels H).card:ℝ) := by exact_mod_cast lower
  have hi : ((exceptionalHeight H).card:ℝ) ≤ 1056*(n:ℝ)^4 := by exact_mod_cast upper
  have pos : 0 < (n:ℝ) := by exact_mod_cast h
  have pos5 := pow_pos pos 5
  have den : (0:ℝ) < (heightModels H).card := by linarith only [lo,pos5]
  apply (div_le_div_iff₀ den pos).2
  calc
    ((exceptionalHeight H).card:ℝ)*n ≤ (1056*(n:ℝ)^4)*n := mul_le_mul_of_nonneg_right hi pos.le
    _ = 1056*(n:ℝ)^5 := by ring
    _ ≤ 1056*(2*((heightModels H).card:ℝ)) := mul_le_mul_of_nonneg_left lo (by norm_num)
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_218745.main := by
  classical
  have grow : Tendsto (Nat.nthRoot 6) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k^6)] with H hi using (Nat.le_nthRoot_iff (by decide)).mpr hi
  have ev := (tendsto_atTop.mp grow) 1
  have lim : Tendsto (fun H : ℕ => ((exceptionalHeight H).card:ℝ)/(heightModels H).card) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun H => by positivity)) _
      ((tendsto_const_div_atTop_nhds_zero_nat (2112:ℝ)).comp grow)
    filter_upwards [ev] with H h using exceptional_fraction H h
  apply (show Tendsto (fun H : ℕ => 1-((exceptionalHeight H).card:ℝ)/(heightModels H).card) atTop (𝓝 1) by
    simpa using tendsto_const_nhds.sub lim).congr'
  filter_upwards [ev] with H h
  have l := (height_estimates H h).1
  have npos : 0 < (Nat.nthRoot 6 H)^5 := pow_pos h _
  have mpos : 0 < (heightModels H).card := by omega
  have pos : (0:ℝ) < (heightModels H).card := by exact_mod_cast mpos
  have eq : (exceptionalHeight H).card + (nonsquareModels H).card = (heightModels H).card :=
    (heightModels H).card_filter_add_card_filter_not (fun v => IsSquare (discriminant v.1 v.2))
  have realEq : ((exceptionalHeight H).card:ℝ) + (nonsquareModels H).card = (heightModels H).card := by exact_mod_cast eq
  apply (eq_div_iff pos.ne').2
  field_simp
  linarith only [realEq]
