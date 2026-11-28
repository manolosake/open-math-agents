import research.erdos1052.WindowCertificate

/-!
# Branching on membership of small primes in the support

Each branch records prime memberships already assumed and primes known to be
absent. A leaf forces its remaining trace and certifies a contradiction.
-/

namespace Erdos1052.ForcedCore

inductive BranchEnd where
  | prime (p : ℕ)
  | excess
  | gap (spare : List ℕ) (twos : ℕ) (weights : List ParentWeight)
deriving Repr

inductive SupportTree where
  | split (q : ℕ) (yes no : SupportTree)
  | leaf (trace : List ℕ) (reason : BranchEnd)
deriving Repr

def SupportTree.check (t : WindowRecord) (I X : Finset ℕ) : SupportTree → Bool
  | .split q yes no => yes.check t (insert q I) X && no.check t I (insert q X)
  | .leaf trace reason =>
    let D := I ∪ trace.toFinset
    let F := D ∪ X
    grow t.core t.listSigma I trace && match reason with
    | .prime p => trialPrime p && decide (p ≠ 2 ∧
      p^((if p ∣ t.core then t.factors.count p else 1)+1) ∣ t.listSigma*shifts D)
    | .excess => decide (2*t.core*supportProd D ≤ t.listSigma*shifts D)
    | .gap spare b weights =>
      spare.all trialPrime && profileOK (permittedParent t.core F) weights &&
      decide (0 < spare.prod ∧ 2^b*(2*t.core*supportProd D) = spare.prod*(t.listSigma*shifts D) ∧
        257*(2:ℚ)^b*windowCap t.core F spare weights < 256*(spare.prod:ℚ))

theorem SupportTree.sound {a : ℕ} {S : Finset ℕ} (t : WindowRecord) (tree : SupportTree)
    (H : Completion a t.core S) (ha : 8 ≤ a) (hodd : ∀ q ∈ S, q ≠ 2)
    (he : sigma t.core = t.listSigma) (hcount : ∀ p, t.factors.count p = t.core.factorization p)
    {I X : Finset ℕ} (hin : I ⊆ S) (hout : ∀ p ∈ X, p ∉ S)
    (h : tree.check t I X = true) : False := by
  induction tree generalizing I X with
  | split q yes no ihY ihN =>
    simp only [SupportTree.check, Bool.and_eq_true] at h
    by_cases hq : q ∈ S
    · exact ihY (Finset.insert_subset hq hin) hout h.1
    · apply ihN hin _ h.2
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hx
      · exact hq
      · exact hout p hx
  | leaf trace reason =>
    simp only [SupportTree.check, Bool.and_eq_true] at h
    obtain ⟨hg, h⟩ := h
    let D := I ∪ trace.toFinset
    have ht : trace.toFinset ⊆ S := grow_sound H (one_dvd (2^a+1)) hin (by simpa [he] using hg)
    have hD : D ⊆ S := Finset.union_subset hin ht
    cases reason with
    | prime p =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      apply seed_odd_budget H hD (one_dvd (2^a+1)) (trialPrime_sound h.1) h.2.1
      simpa only [one_mul, he, ← hcount p] using h.2.2
    | excess =>
      simp only [decide_eq_true_eq] at h
      exact (Nat.not_le_of_lt (strict_ratio H hD)) (by simpa only [he] using h)
    | gap spare b weights =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hsp,hprofile⟩,hp,hn,hg⟩ := h
      have hf : ∀ q ∈ S\D, q ∉ D ∪ X := by
        intro q hq hbad
        rcases Finset.mem_union.mp hbad with hd | hx
        · exact (Finset.mem_sdiff.mp hq).2 hd
        · exact hout q hx (Finset.mem_sdiff.mp hq).1
      exact profile_gap_impossible H ha hodd hD hf hsp hprofile hp (by simpa only [he] using hn) hg

structure ConditionalRecord where
  core : ℕ
  factors : List ℕ
  short : List ShortCase
  tree : SupportTree
deriving Repr

def ConditionalRecord.base (t : ConditionalRecord) : WindowRecord :=
  ⟨t.core, t.factors, [], [], 0, [], t.short⟩

def ConditionalRecord.valid (t : ConditionalRecord) : Bool :=
  t.factors.all trialPrime && decide (t.factors.prod=t.core ∧ t.core ≠ 9) &&
    t.tree.check t.base ∅ ∅ &&
    (List.range 7).all fun i => t.base.smallOK (i+1) (t.base.caseAt i)

theorem ConditionalRecord.no_completion {a : ℕ} {S : Finset ℕ} (t : ConditionalRecord)
    (hv : t.valid = true) (H : Completion a t.core S) (ha : 0 < a)
    (hc : Odd t.core) (hodd : ∀ q ∈ S, q ≠ 2) : False := by
  simp only [ConditionalRecord.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hfs, hp, h9⟩, ht⟩, hs⟩ := hv
  have he : sigma t.core = t.base.listSigma := sigma_from_factors t.factors hp hfs
  have hcount (p : ℕ) : t.base.factors.count p = t.core.factorization p := by
    rw [← Nat.primeFactorsList_count_eq]
    exact (Nat.primeFactorsList_unique hp (fun p h => trialPrime_sound (List.all_eq_true.mp hfs p h))).count_eq p
  by_cases h8 : 8 ≤ a
  · exact t.tree.sound t.base H h8 hodd he hcount (Finset.empty_subset _) (by simp) ht
  · have h := List.all_eq_true.mp hs (a-1) (List.mem_range.mpr (by omega))
    rw [show a-1+1=a by omega] at h
    exact h9 (t.base.small_classify _ H hc hodd he hcount h).2.1

end Erdos1052.ForcedCore
