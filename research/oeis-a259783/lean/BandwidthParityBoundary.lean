import BandwidthParityTable

/-! # Reducing the parity of the width-ten permanent to a ten-dimensional boundary system -/

namespace BandwidthParity
open Finset Matrix

theorem value_left (y : Fin 10 → F) {t : ℕ} (ht : t<10) : value y t = 0 := by
  unfold value
  apply sum_eq_zero
  intro j _
  rw [first_rows.1 ⟨t,ht⟩ j,zero_mul]

theorem value_seed (y : Fin 10 → F) (i : Fin 10) : value y (10+i.val) = y i := by
  unfold value
  simp_rw [first_rows.2]
  simp [ite_mul]

theorem form_rec (t : ℕ) (j : Fin 10) : window (fun a => form a j) t = 0 := by
  let r : Fin 110 := ⟨t%110,Nat.mod_lt _ (by decide)⟩
  simpa only [window,form,r,Nat.mod_add_mod] using table_rec r j

theorem value_rec (y : Fin 10 → F) (t : ℕ) : window (value y) t = 0 := by
  unfold window value
  simp_rw [omit_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h := congrArg (fun a : F => a*y j) (form_rec t j)
  simpa only [window,sum_mul,ite_mul,zero_mul] using h

def firstTwenty (x : ℕ → F) (t : ℕ) : F :=
  ∑ k : Fin 20, if k.val=10 then 0 else x (t+k.val)

theorem split_window (x : ℕ → F) (t : ℕ) :
    window x t = firstTwenty x t + x (t+20) := by
  unfold window
  rw [Fin.sum_univ_castSucc]
  rfl

/-- The last coordinate in each row has coefficient one, so a zero left boundary and
ten initial coordinates determine the whole finite solution. -/
theorem finite_uniqueness (n : ℕ) (x y : ℕ → F)
    (start : ∀ t, t<20 → x t=y t)
    (hx : ∀ t, t<n → window x t=0) (hy : ∀ t, t<n → window y t=0) :
    ∀ u, u<n+20 → x u=y u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu
    by_cases small : u<20
    · exact start u small
    let t := u-20
    have tu : t+20=u := by dsimp [t]; omega
    have tn : t<n := by omega
    have same : firstTwenty x t=firstTwenty y t := by
      apply sum_congr rfl
      intro k _
      have lt : t+k.val<u := by have := k.isLt; omega
      rw [ih _ lt (by omega)]
    have ex := hx t tn
    have ey := hy t tn
    rw [split_window,tu,same] at ex
    rw [split_window,tu] at ey
    exact add_left_cancel (ex.trans ey.symm)

def initialSeed {n : ℕ} (v : Fin n → F) : Fin 10 → F := fun i => pad v (10+i.val)

theorem padded_agreement {n : ℕ} (v : Fin n → F) (hv : band n *ᵥ v = 0) :
    ∀ t, t<n+20 → pad v t = value (initialSeed v) t := by
  apply finite_uniqueness
  · intro t ht
    by_cases left : t<10
    · rw [pad_left v left,value_left _ left]
    · let j : Fin 10 := ⟨t-10,by omega⟩
      have eq : 10+j.val=t := by dsimp [j]; omega
      rw [←eq,value_seed]
      rfl
  · intro t ht
    exact (window_eq v ⟨t,ht⟩).trans (congrFun hv ⟨t,ht⟩)
  · intro t _; exact value_rec _ t

def restricted (n : ℕ) (y : Fin 10 → F) : Fin n → F := fun i => value y (10+i.val)

theorem boundary_apply (n : ℕ) (y : Fin 10 → F) (i : Fin 10) :
    (boundaryMatrix n *ᵥ y) i = value y (n+10+i.val) := rfl

theorem agrees_on_window {n : ℕ} (y : Fin 10 → F) (hy : boundaryMatrix n *ᵥ y=0)
    (t : ℕ) (ht : t<n+20) : pad (restricted n y) t = value y t := by
  by_cases left : t<10
  · rw [pad_left _ left, value_left _ left]
  by_cases middle : t<n+10
  · let j : Fin n := ⟨t-10,by omega⟩
    have eq : 10+j.val=t := by dsimp [j]; omega
    rw [←eq,pad_inside]
    rfl
  · let i : Fin 10 := ⟨t-(n+10),by omega⟩
    have eq : n+10+i.val=t := by dsimp [i];omega
    rw [pad_right _ (by omega),←eq,←boundary_apply]
    exact (congrFun hy i).symm

theorem kernel_equiv (n : ℕ) : (∃ v ≠ 0, band n *ᵥ v=0) ↔
    ∃ y ≠ 0, boundaryMatrix n *ᵥ y=0 := by
  constructor
  · rintro ⟨v,vne,hv⟩
    let y := initialSeed v
    have ag := padded_agreement v hv
    refine ⟨y,?_,?_⟩
    · intro zero; apply vne; funext i
      have eq := ag (10+i.val) (by have := i.isLt; omega)
      change pad v (10+i.val)=value y (10+i.val) at eq
      simpa [zero,value] using eq
    · funext i
      have eq := ag (n+10+i.val) (by have := i.isLt; omega)
      rw [boundary_apply]
      exact eq.symm.trans (pad_right _ (by omega))
  · rintro ⟨y,yne,hy⟩
    let v := restricted n y
    have ag := agrees_on_window y hy
    refine ⟨v,?_,?_⟩
    · intro zero; apply yne; funext i
      have eq := ag (10+i.val) (by have := i.isLt; omega)
      change pad v (10+i.val)=value y (10+i.val) at eq
      rw [value_seed,zero] at eq
      simpa [pad] using eq.symm
    · funext i
      rw [←window_eq]
      change window (pad (restricted n y)) i.val=0
      rw [←value_rec y i.val]
      apply sum_congr rfl
      intro k _
      rw [ag _ (by have := i.isLt; have := k.isLt; omega)]

theorem det_zero_iff (n : ℕ) : (band n).det = 0 ↔ (boundaryMatrix n).det = 0 := by
  rw [←Matrix.exists_mulVec_eq_zero_iff,←Matrix.exists_mulVec_eq_zero_iff]
  exact kernel_equiv n

theorem boundary_mod (n : ℕ) : boundaryMatrix (n%110)=boundaryMatrix n := by
  ext i j
  simp only [boundaryMatrix,form,Nat.add_assoc,Nat.mod_add_mod]

theorem parity (n : ℕ) : (OMA.S_oeis_a259783.sequence n : F) =
    if isOddResidue n then 1 else 0 := by
  let r : Fin 110 := ⟨n%110,Nat.mod_lt _ (by decide)⟩
  have eq : boundaryMatrix r.val=boundaryMatrix n := boundary_mod n
  have same : isOddResidue r.val=isOddResidue n := by simp [isOddResidue,r]
  rw [count_det]
  cases h : isOddResidue n with
  | false =>
    obtain ⟨ne,ker⟩ := rank_deficient r (same.trans h)
    rw [eq] at ker
    exact (det_zero_iff n).mpr (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,ne,ker⟩)
  | true =>
    have inverse := rank_full r (same.trans h)
    rw [eq] at inverse
    have ne : (band n).det≠0 := fun z => Matrix.det_ne_zero_of_left_inverse inverse ((det_zero_iff n).mp z)
    have all : ∀ a : F, a≠0 → a=1 := by decide
    exact all _ ne

theorem parity_period (n : ℕ) : (OMA.S_oeis_a259783.sequence (n+110) : F) =
    (OMA.S_oeis_a259783.sequence n : F) := by
  have periodic : isOddResidue (n+110) = isOddResidue n := by simp [isOddResidue]
  exact (parity (n+110)).trans
    ((congrArg (fun b : Bool => if b then (1:F) else 0) periodic).trans (parity n).symm)

end BandwidthParity
