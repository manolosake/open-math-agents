import research.erdos1052.FiveKernelRootProduct

/-!
# Profiles with checks on the chosen odd factor of a shifted prime

The forest charges a prime only to the least odd factor of its successor
outside the repeated-prime set. The eligibility test can therefore depend
on both entries of an edge.
-/

namespace Erdos1052.ForcedCore

def directedProfileOK (special : Finset ℕ) (edge : ℕ → ℕ → Bool) (rows : List ParentWeight) : Bool :=
  rows.all fun row => decide (1 ≤ row.cap ∧ row.cap ≤ potential row.prime ∧
    (row.prime ∉ special → windowValue (edge row.prime) row.width (profileWeight rows) row.prime ≤ row.cap))

theorem directed_profile_ranges {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true) :
    seededProfileOK (rows.map ParentWeight.prime).toFinset (fun _ => false) rows = true := by
  apply List.all_eq_true.mpr
  intro row mem
  have cert := of_decide_eq_true (List.all_eq_true.mp checked row mem)
  apply decide_eq_true
  refine ⟨cert.1,cert.2.1,?_⟩
  intro absent
  exact (absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨row,mem,rfl⟩))).elim

theorem directed_profile_of_restricting_edges
    {special : Finset ℕ} {edge restricted : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true)
    (imp : ∀ r p, restricted r p = true → edge r p = true) :
    directedProfileOK special restricted rows = true := by
  apply List.all_eq_true.mpr
  intro row mem
  have cert := of_decide_eq_true (List.all_eq_true.mp checked row mem)
  apply decide_eq_true
  refine ⟨cert.1,cert.2.1,?_⟩
  intro ordinary
  have old := cert.2.2 ordinary
  unfold windowValue at old ⊢
  generalize List.range row.width = candidates at old ⊢
  induction candidates with
  | nil => exact old
  | cons k rest ih =>
    simp only [List.map_cons,maxList,max_le_iff] at old ⊢
    refine ⟨?_,ih old.2⟩
    split
    · rename_i ok
      simpa only [if_pos (imp _ _ ok)] using old.1
    · exact cert.1

theorem directed_profile_child {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true) {p r : ℕ}
    (pp : p.Prime) (p2 : p≠2) (pr : r.Prime) (r2 : r≠2) (div : r∣1+p)
    (ok : edge r p = true) (ordinary : r∉special) :
    abundance p*profileWeight rows p ≤ profileWeight rows r := by
  have range (q : ℕ) := (seededProfile_bounds (directed_profile_ranges checked) q).2
  cases found : rows.find? (fun row => row.prime == r) with
  | none =>
    rw [show profileWeight rows r=potential r by simp only [profileWeight,found]]
    apply (mul_le_mul_of_nonneg_left (range p) (by unfold abundance; positivity)).trans
    apply charge_le_at_floor (by have := pp.two_le; omega) (by have := pr.two_le; omega)
    exact child_size pp p2 pr r2 div
  | some row =>
    have hr : row.prime=r := by
      simpa using List.find?_some (p := fun e : ParentWeight => e.prime == r) found
    have data := of_decide_eq_true (List.all_eq_true.mp checked row (List.mem_of_find?_eq_some found))
    have small := parent_window_bound (edge r) row.width (profileWeight rows) range pp p2 pr r2 div ok
    rw [show profileWeight rows r=row.cap by simp only [profileWeight,found]]
    exact small.trans (hr ▸ data.2.2 (fun h => ordinary (hr ▸ h)))

private theorem abundance_reciprocal {p : ℕ} (pos : 0<p) :
    abundance p = 1+1/(p:ℚ) := by
  unfold abundance
  rw [add_div,div_self (by exact_mod_cast pos.ne')]

theorem five_directed_weighted_leaves {special : Finset ℕ} {edge : ℕ → ℕ → Bool} {rows : List ParentWeight}
    (checked : directedProfileOK special edge rows = true)
    {a e : ℕ} {P : Finset ℕ} (prime : ∀ p ∈ P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p∈P, ∀ r∈P, r∣1+p →
      (∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c) → edge r p=true)
    (exception : ∀ p∈P, ∀ r∈P, r∈special → r∣1+p →
      abundance p*profileWeight rows p ≤ profileWeight rows r) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c≠2 → c∣q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
        ∏ q ∈ L, abundance q*profileWeight rows q := by
  let β (p : ℕ) := abundance p*profileWeight rows p
  have hB (p : ℕ) (hp : p∈P) : 1+1/(p:ℚ) ≤ β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    have bounds := seededProfile_bounds (directed_profile_ranges checked) p
    have p2 : 2<p := by have := (prime p hp).1.two_le; have := (prime p hp).2; omega
    have nonneg : 0≤abundance p := by unfold abundance; positivity
    constructor
    · rw [← abundance_reciprocal (prime p hp).1.pos]
      exact le_mul_of_one_le_right nonneg bounds.1
    · change abundance p*profileWeight rows p ≤ terminalFactor p
      rw [← charge_eq p2]
      exact mul_le_mul_of_nonneg_left bounds.2 nonneg
  have hK (c : ℕ) (cp : c.Prime) (dc : c∣5^e) : c∈({5}:Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_five).mp (cp.dvd_of_dvd_pow dc))
  obtain ⟨L,sub,leaves,lower⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen prime hK (by positivity) balance β hB
      (fun p hp r hr div minimal _ => by
        have d : r∣1+p := by simpa only [Nat.add_comm 1 p] using div
        have edgeStep : abundance p*profileWeight rows p ≤ profileWeight rows r := by
          by_cases h : r∈special
          · exact exception p hp r hr h d
          · have min' : ∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c :=
              fun c cp c2 c5 hd => minimal c cp c2 (fun h => c5 (Finset.mem_singleton.mp h))
                (by simpa only [Nat.add_comm 1 p] using hd)
            exact directed_profile_child checked (prime p hp).1 (prime p hp).2
              (prime r hr).1 (prime r hr).2 d (permitted p hp r hr d min') h
        have nonneg : 0≤abundance r := by unfold abundance; positivity
        simpa only [β,abundance_reciprocal (prime r hr).1.pos] using
          (mul_le_mul_of_nonneg_left edgeStep nonneg))
  refine ⟨L,sub,fun q hq c cp c2 div => Finset.mem_singleton.mp (leaves q hq c cp c2 div),?_⟩
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,β] using lower

end Erdos1052.ForcedCore
