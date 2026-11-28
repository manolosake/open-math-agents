import research.erdos1052.ParentProfile

/-! A computable eligibility test and upper bound for a fixed core and prime-weight profile. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

def permittedParent (c : ℕ) (D : Finset ℕ) (q : ℕ) : Bool :=
  decide (¬q ∣ c ∧ q ∉ D) &&
    (List.range 31).all (fun i => decide (q ≤ i+2 ∨ ¬(i+2) ∣ q))

theorem permittedParent_of_prime {q c : ℕ} {D : Finset ℕ} (hp : q.Prime)
    (hc : ¬q ∣ c) (hD : q ∉ D) : permittedParent c D q = true := by
  simp only [permittedParent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hc, hD⟩, ?_⟩
  intro i _
  by_cases hi : q ≤ i+2
  · exact Or.inl hi
  · refine Or.inr fun hd => ?_
    rcases (Nat.dvd_prime hp).mp hd with e | e <;> omega

def windowCap (c : ℕ) (D : Finset ℕ) (spare : List ℕ) (rows : List ParentWeight) : ℚ :=
  let w := profileWeight rows
  (spare.map w).prod*(256/255 : ℚ)*
    ∏ q ∈ smallMersennes.filter (fun q => ¬q ∣ c ∧ q ∉ D), (abundance q*w q)

end Erdos1052.ForcedCore
