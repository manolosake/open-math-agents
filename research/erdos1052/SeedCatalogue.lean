import research.erdos1052.FermatSeed

/-!
# Fast membership in a kernel-checked collection of seed certificates

Internal pivots choose a subtree. Soundness only uses the checked certificate
at a matching leaf; a misplaced pivot could omit a match but cannot add one.
-/

namespace Erdos1052.ForcedCore

inductive SeedTree where
  | leaf (rows : List Certificate)
  | fork (pivot : ℕ) (lo hi : SeedTree)

def SeedTree.valid (k : ℕ) : SeedTree → Bool
  | .leaf rs => rs.all (Certificate.seedAccepts k)
  | .fork _ lo hi => lo.valid k && hi.valid k

def SeedTree.contains (c : ℕ) : SeedTree → Bool
  | .leaf rs => rs.any (fun t => decide (t.core = c))
  | .fork pivot lo hi => if c < pivot then lo.contains c else hi.contains c

theorem SeedTree.fork_valid {k pivot : ℕ} {lo hi : SeedTree}
    (hl : lo.valid k = true) (hr : hi.valid k = true) :
    (SeedTree.fork pivot lo hi).valid k = true := by
  simpa only [SeedTree.valid, Bool.and_eq_true] using And.intro hl hr

theorem SeedTree.no_completion {k m c : ℕ} {S : Finset ℕ} (tree : SeedTree)
    (hv : tree.valid k = true) (hit : tree.contains c = true) :
    ¬Completion (2^k*(2*m+1)) c S := by
  induction tree with
  | leaf rs =>
    obtain ⟨t, ht, hcore⟩ := List.any_eq_true.mp hit
    have he : t.core = c := of_decide_eq_true hcore
    rw [← he]
    exact Certificate.seed_no_completion (List.all_eq_true.mp hv t ht)
  | fork pivot lo hi ihlo ihhi =>
    simp only [SeedTree.valid, Bool.and_eq_true] at hv
    obtain ⟨hl, hr⟩ := hv
    simp only [SeedTree.contains] at hit
    split at hit
    · exact ihlo hl hit
    · exact ihhi hr hit

end Erdos1052.ForcedCore
