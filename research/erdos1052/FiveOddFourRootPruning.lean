import research.erdos1052.FiveOddFourHigh1459Profile

/-! A common checked profile can be used for several missing roots. -/

namespace Erdos1052.ForcedCore

private theorem slot_gate_to_11 {missing p : ℕ} (no11 : ¬11∣p+1)
    (h : oddFourSlotGate missing false p=true) : oddFourSlotGate 11 false p=true := by
  simp only [oddFourSlotGate,Bool.and_eq_true,Bool.false_eq_true,if_false,decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨res,large,_,no3,no313,_⟩,slot499⟩,slots⟩,trial⟩ := h
  have notEleven : p≠11 := by
    rcases res with simple|residue <;> omega
  exact ⟨⟨⟨⟨res,large,notEleven,no3,no313,no11⟩,slot499⟩,slots⟩,trial⟩

theorem high1459_gate_to_11 {missing p : ℕ} (h : oddFourHigh1459Gate missing p=true) :
    oddFourHigh1459Gate 11 p=true := by
  simp only [oddFourHigh1459Gate,Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨base,shifts⟩,notBanned⟩,factors⟩,squares⟩ := h
  have no11 := of_decide_eq_true (List.all_eq_true.mp factors 11 (by decide +kernel))
  have keepBase : oddFour997Gate 11 p=true := by
    simp only [oddFour997Gate,Bool.and_eq_true] at base ⊢
    exact ⟨⟨slot_gate_to_11 no11 base.1.1,base.1.2⟩,base.2⟩
  exact ⟨⟨⟨⟨keepBase,shifts⟩,notBanned⟩,factors⟩,squares⟩

theorem high1459_edge_to_11 {missing r p : ℕ}
    (h : oddFourHigh1459Edge missing r p=true) : oddFourHigh1459Edge 11 r p=true := by
  simp only [oddFourHigh1459Edge,Bool.and_eq_true] at h ⊢
  exact ⟨⟨high1459_gate_to_11 h.1.1,h.1.2⟩,h.2⟩

theorem high1459_keep_to_11 {missing cut p : ℕ} (h : oddFourHigh1459KeepAt missing cut p=true) :
    oddFourHigh1459KeepAt 11 cut p=true := by
  by_cases small : p≤cut
  · simp only [oddFourHigh1459KeepAt,if_pos small] at h ⊢
    exact high1459_gate_to_11 h
  · simp only [oddFourHigh1459KeepAt,if_neg small]

theorem high1459_keep_missing_false {missing cut : ℕ} (small : missing≤cut) :
    oddFourHigh1459KeepAt missing cut missing=false := by
  simp [oddFourHigh1459KeepAt,small,oddFourHigh1459Gate,oddFour997Gate,oddFourSlotGate]

theorem directed_root_rectangle_remove
    {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    {cutoff iMax jCount i j : ℕ} {keep restricted : ℕ → Bool}
    (minimumCutoff : 2≤cutoff) (checked : directedProfileOK special edge rows=true)
    (imp : ∀ p, restricted p=true → keep p=true)
    (first : i∈Finset.Icc 1 iMax) (second : j∈Finset.range jCount)
    (removed : restricted (2^i*5^j-1)=false) :
    directedRootRectangleSizedAt iMax jCount cutoff restricted rows ≤
      directedRootRectangleSizedAt iMax jCount cutoff keep rows /
        directedRootFilteredFactorAt cutoff keep rows i j := by
  let rectangle := Finset.Icc 1 iMax ×ˢ Finset.range jCount
  let entry : ℕ × ℕ := (i,j)
  let old (v : ℕ × ℕ) := directedRootFilteredFactorAt cutoff keep rows v.1 v.2
  let new (v : ℕ × ℕ) := directedRootFilteredFactorAt cutoff restricted rows v.1 v.2
  have mem : entry∈rectangle := Finset.mem_product.mpr ⟨first,second⟩
  have oldOne (v : ℕ × ℕ) : 1≤old v :=
    directed_root_filtered_factor_at_one minimumCutoff (directed_profile_ranges checked) keep _ _
  have newOne (v : ℕ × ℕ) : 1≤new v :=
    directed_root_filtered_factor_at_one minimumCutoff (directed_profile_ranges checked) restricted _ _
  have monotone (v : ℕ × ℕ) : new v≤old v := by
    by_cases ok : restricted (2^v.1*5^v.2-1)=true
    · simp [new,old,directedRootFilteredFactorAt,ok,imp _ ok]
    · simpa [new,directedRootFilteredFactorAt,ok] using oldOne v
  have drop : new entry=1 := by
    simp [entry,new,directedRootFilteredFactorAt,removed]
  have rootNew : directedRootRectangleSizedAt iMax jCount cutoff restricted rows =
      ∏ v∈rectangle,new v := (Finset.prod_product _ _ new).symm
  have rootOld : directedRootRectangleSizedAt iMax jCount cutoff keep rows =
      ∏ v∈rectangle,old v := (Finset.prod_product _ _ old).symm
  rw [rootNew,rootOld]
  change (∏ v∈rectangle,new v) ≤ (∏ v∈rectangle,old v)/old entry
  apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one (oldOne entry))).mpr
  calc
    _ = (∏ v∈rectangle.erase entry,new v)*old entry := by
      rw [← Finset.prod_erase_mul _ _ mem,drop,mul_one]
    _ ≤ (∏ v∈rectangle.erase entry,old v)*old entry :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod (fun v _ => zero_le_one.trans (newOne v)) (fun v _ => monotone v))
        (zero_le_one.trans (oldOne entry))
    _ = _ := Finset.prod_erase_mul _ _ mem

end Erdos1052.ForcedCore
