import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Credit: @manolosake

Separate classical decoding from the finite local quantum protocol.
For 8q blocks of k pairs the syndrome count is 2^(6kq). The nonidentity
Pauli words number 2^(16kq)-1. A zero syndrome leaves 2^(10kq)-1 such
words. The counting argument needs only the relation between these sizes.

H1 selects a deterministic decoder against a possibly nonuniform source.
H2 counts colliding pairs by averaging a transitive family of permutations.
H3 derives transitivity from reindexing along anticommuting pairs.
H4 is the physical implementation obligation. It includes the source
distribution, the list of correctable errors and the local measurements.
No construction at the optical threshold is assumed here.
-/

namespace OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H3_R1

open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise

/-- Weighted decoding on a finite list, with no independence assumption. -/
def H1 : Prop :=
  ∀ (w m D : ℕ), 0 < D →
    ∀ (p : Fin (w+1) → ℝ) (L : Finset (Fin (w+1)))
      (s : Fin (m+1) → Fin (w+1) → ℕ),
      (∀ x, 0 ≤ p x) → (∑ x ∈ L, p x) ≤ 1 →
      (∀ x y, x ≠ y →
        (∑ c, if s c x = s c y then (1 : ℝ) else 0) ≤ ((m:ℝ)+1) / D) →
      ∃ (c : Fin (m+1)) (d : ℕ → Fin (w+1)),
        (∑ x ∈ L, p x) - (L.card : ℝ) / D ≤
          ∑ x ∈ L, if d (s c x) = x then p x else 0

/-- The fraction of codes giving a zero syndrome on any fixed nonzero
difference is at most the reciprocal of the syndrome count. -/
def H2 : Prop :=
  ∀ (v m D : ℕ), 0 < D →
    ∀ (T : Fin (m+1) → Equiv.Perm (Fin (v+1))) (Z : Finset (Fin (v+1))),
      (Z.card + 1) * D = v + 2 →
      (∀ u z, ∃ e : Equiv.Perm (Fin (m+1)), ∀ c, T (e c) u = T c z) →
      ∀ u, (∑ c, if T c u ∈ Z then (1 : ℝ) else 0) ≤ ((m:ℝ)+1) / D

/-- In a nondegenerate binary pairing two nonzero labels are at most
two anticommutation moves apart. Reindex codes along each move. -/
def H3 : Prop :=
  ∀ (v m : ℕ) (T : Fin (m+1) → Equiv.Perm (Fin (v+1)))
    (B : Fin (v+1) → Fin (v+1) → ZMod 2),
    (∀ u z, B u z = B z u) → (∀ u, ∃ a, B u a = 1) →
    (∀ a b, a ≠ b → ∃ z, ∀ u, B u z = B u a + B u b) →
    (∀ u z, B u z = 1 → ∃ e : Equiv.Perm (Fin (m+1)), ∀ c, T (e c) u = T c z) →
    ∀ u z, ∃ e : Equiv.Perm (Fin (m+1)), ∀ c, T (e c) u = T c z

/-- Finite LOCC realization. Each code and decision rule must be usable
on the physical block, including all failures and unused transmissions. -/
def H4 : Prop :=
  ∀ (δ : ℝ) (n k : ℕ), 0 < δ → δ < 1 → 0 < n → 0 < k →
    (∃ f : Amplitude → ℝ, Protocol (1-δ) (2^k) n f ∧ (9 : ℝ)/10 ≤ f initial) →
    ∀ (q N r : ℕ), 0 < q → 8*q*n ≤ N → r ≤ 2*k*q →
      ∃ (p : ℝ) (w v m : ℕ) (μ : Fin (w+1) → ℝ) (L : Finset (Fin (w+1)))
        (s : Fin (m+1) → Fin (w+1) → ℕ) (T : Fin (m+1) → Equiv.Perm (Fin (v+1)))
        (Z : Finset (Fin (v+1))) (B : Fin (v+1) → Fin (v+1) → ZMod 2),
        0 ≤ p ∧ p ≤ 1/10 ∧ (∀ x, 0 ≤ μ x) ∧ (∑ x ∈ L, μ x) ≤ 1 ∧
        1 - (∑ i ∈ Finset.range (8*q+1), if q < i then
          p^i * (1-p)^(8*q-i) * ((8*q).choose i : ℝ) else 0) ≤ ∑ x ∈ L, μ x ∧
        (L.card : ℝ) ≤ (∑ i ∈ Finset.range (q+1),
          ((4 : ℝ)^k - 1)^i * ((8*q).choose i : ℝ)) ∧
        (Z.card + 1) * (64^k)^q = v + 2 ∧
        (∀ u z, B u z = B z u) ∧ (∀ u, ∃ a, B u a = 1) ∧
        (∀ a b, a ≠ b → ∃ z, ∀ u, B u z = B u a + B u b) ∧
        (∀ u z, B u z = 1 → ∃ e : Equiv.Perm (Fin (m+1)), ∀ c, T (e c) u = T c z) ∧
        (∀ x y, x ≠ y → ∃ u, ∀ c, s c x = s c y ↔ T c u ∈ Z) ∧
        ∀ (c : Fin (m+1)) (d : ℕ → Fin (w+1)),
          ∃ g, Protocol (1-δ) (2^r) N g ∧ g initial ≤ 1 ∧
            (∑ x ∈ L, if d (s c x) = x then μ x else 0) ≤ g initial

theorem main : H1 → H2 → H3 → H4 → OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2.H3 := by
  intro decode count orbit physical δ n k hδ hy hn hk src q N r hq fit out
  obtain ⟨p,w,v,m,μ,L,s,T,Z,B,hp,hp',pos,total,mass,size,cardB,symm,nd,addB,
    move,identify,implement⟩ := physical δ n k hδ hy hn hk src q N r hq fit out
  let D : ℕ := (64^k)^q
  have hd : 0 < D := by unfold D; positivity
  have bound := count v m D hd T Z cardB (orbit v m T B symm nd addB move)
  have coll : ∀ x y, x ≠ y →
      (∑ c, if s c x = s c y then (1 : ℝ) else 0) ≤ ((m:ℝ)+1) / D := by
    intro x y h
    obtain ⟨u, eq⟩ := identify x y h
    simpa only [eq] using bound u
  obtain ⟨c,d,success⟩ := decode w m D hd μ L s pos total coll
  obtain ⟨g,legal,upper,lower⟩ := implement c d
  refine ⟨g, p, legal, hp, hp', upper, ?_⟩
  have den : (D : ℝ) = ((64 : ℝ)^k)^q := by unfold D; norm_cast
  rw [den] at success
  exact (sub_le_sub mass (div_le_div_of_nonneg_right size (by positivity))).trans
    (success.trans lower)

end OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H3_R1
