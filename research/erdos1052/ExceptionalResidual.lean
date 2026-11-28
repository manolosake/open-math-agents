import research.erdos1052.FermatTrillionCensus

/-!
# Common residual balance for the two candidate cores

The forced support differs for the two cores, but after removing it their
necessary balance is exactly the same. The odd part on its right has only
the simple primes still free and one additional factor 349.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

def grow (c n : ℕ) (D : Finset ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => trialPrime q && decide (q ≠ 2 ∧ ¬q ∣ c ∧ q ∣ n*shifts D) &&
      grow c n (insert q D) qs

theorem grow_sound {a c K : ℕ} {S D : Finset ℕ} {qs : List ℕ}
    (H : Completion a c S) (hK : K ∣ 2^a+1) (hD : D ⊆ S)
    (h : grow c (K*sigma c) D qs = true) : qs.toFinset ⊆ S := by
  induction qs generalizing D with
  | nil => simp
  | cons q qs ih =>
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq, h2, hc, hv⟩, hn⟩ := h
    have hm := seed_forced_prime H hD hK (trialPrime_sound hq) h2 hc hv
    simpa only [List.toFinset_cons] using Finset.insert_subset hm (ih (Finset.insert_subset hm hD) hn)

theorem sigma_from_factors {c : ℕ} (fs : List ℕ)
    (hprod : fs.prod = c) (hp : fs.all trialPrime = true) :
    sigma c = ∏ q ∈ fs.toFinset, (1 + q ^ fs.count q) := by
  have perm := Nat.primeFactorsList_unique hprod
    (fun p h => trialPrime_sound (List.all_eq_true.mp hp p h))
  have hf : fs.toFinset = c.primeFactors := by
    ext p
    simpa only [← Nat.toFinset_factors, List.mem_toFinset] using (perm.mem_iff (a := p))
  have he (q : ℕ) : fs.count q = c.factorization q := by
    rw [← Nat.primeFactorsList_count_eq]
    exact perm.count_eq q
  simp [sigma, hf, he]


private def path0 : List ℕ := [61, 313, 641, 60901, 6700417, 31, 37, 107, 157, 823, 3350209, 19, 79, 103, 335021, 13, 55837, 7, 27919]

private theorem sigma0 : sigma 18498526875 = 18604524688 := by
  rw [sigma_from_factors (c := 18498526875) [3, 3, 3, 3, 3, 5, 5, 5, 5, 349, 349] (by decide +kernel) (by decide +kernel)]
  decide +kernel

private def path1 : List ℕ := [313, 547, 641, 60901, 6700417, 37, 107, 137, 157, 823, 3350209, 19, 23, 79, 103, 335021, 13, 55837, 7, 27919]

private theorem sigma1 : sigma 166486741875 = 166830737776 := by
  rw [sigma_from_factors (c := 166486741875) [3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 349, 349] (by decide +kernel) (by decide +kernel)]
  decide +kernel

structure Residual (a : ℕ) (T : Finset ℕ) : Prop where
  primes : ∀ q ∈ T, q.Prime ∧ q ≠ 2
  no_three : 3 ∉ T
  no_seven : 7 ∉ T
  no_anchor : 349 ∉ T
  shift_dvd : shifts T ∣ 2^a * supportProd (insert 349 T)
  balance : (2^a+1) * 2^40 * shifts T = 2^a * (349*fermatSeed 5) * supportProd T

/-- Cancel the factors of an arbitrary known subset of a balancing support. -/
theorem strip_forced_balance {a c n d : ℕ} {D S : Finset ℕ} (H : Completion a c S)
    (hd : D ⊆ S) (eqn : n*(2*c*supportProd D) = d*(sigma c*shifts D)) :
    (2^a+1)*n*shifts (S \ D) = 2^a*d*supportProd (S \ D) := by
  let T := S \ D
  have hs : shifts T * shifts D = shifts S := Finset.prod_sdiff hd
  have hp : supportProd T * supportProd D = supportProd S := Finset.prod_sdiff hd
  let F := sigma c * shifts D
  let P := 2*c*supportProd D
  have hF : 0 < F := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  have base : (2^a+1)*F*shifts T = 2^a*P*supportProd T := by
    calc
      _ = (2^a+1)*sigma c*(shifts T*shifts D) := by dsimp [F]; ring
      _ = 2*(2^a*c)*supportProd S := hs ▸ H.balance
      _ = _ := by rw [← hp]; dsimp [P]; ring
  have eqn' : n*P = d*F := eqn
  apply Nat.eq_of_mul_eq_mul_left hF
  calc
    _ = n*((2^a+1)*F*shifts T) := by ring
    _ = 2^a*(n*P)*supportProd T := by rw [base]; ring
    _ = _ := by rw [eqn']; ring

private theorem strip_core {a c : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (hK : fermatSeed 5 ∣ 2^a+1) (qs : List ℕ)
    (grow_ok : grow c (fermatSeed 5*sigma c) ∅ qs = true)
    (eqn : 2^40 * (2*c*supportProd qs.toFinset) =
      (349*fermatSeed 5)*(sigma c*shifts qs.toFinset))
    (hOdd : ∀ q ∈ S, q ≠ 2)
    (h3 : 3 ∣ c) (h7 : 7 ∈ qs.toFinset) (h349 : 349 ∣ c) :
    Residual a (S \ qs.toFinset) := by
  let D := qs.toFinset
  let T := S \ D
  have hd : D ⊆ S := grow_sound H hK (Finset.empty_subset _) grow_ok
  have sub : T ⊆ S := Finset.sdiff_subset
  have ha : 349 ∉ T := fun h => (H.primes _ (sub h)).2 h349
  have clean : (2^a+1)*2^40*shifts T = 2^a*(349*fermatSeed 5)*supportProd T :=
    strip_forced_balance H hd eqn
  obtain ⟨u, hu⟩ := hK
  have can : (u*2^40)*shifts T = 2^a*349*supportProd T := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < fermatSeed 5 by decide)
    calc
      _ = (fermatSeed 5*u)*2^40*shifts T := by ring
      _ = 2^a*(349*fermatSeed 5)*supportProd T := hu ▸ clean
      _ = _ := by ring
  refine ⟨fun q hq => ⟨(H.primes _ (sub hq)).1, hOdd q (sub hq)⟩,
    fun h => (H.primes _ (sub h)).2 h3, fun h => (Finset.mem_sdiff.mp h).2 h7, ha, ?_, clean⟩
  change shifts T ∣ 2^a * (∏ q ∈ insert 349 T, q)
  rw [Finset.prod_insert ha, ← mul_assoc]
  change shifts T ∣ 2^a*349*supportProd T
  rw [← can]
  exact dvd_mul_left _ _


theorem exceptional_residual {a c : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (hodd : ∀ q ∈ S, q ≠ 2) (hmod : a % 64 = 32)
    (he : c = 18498526875 ∨ c = 166486741875) : ∃ T, Residual a T := by
  have ha : a = 2^5*(2*(a/64)+1) := by omega
  have hK : fermatSeed 5 ∣ 2^a + 1 := by
    conv_rhs => rw [ha]
    exact fermatSeed_dvd 5 (a/64)
  rcases he with rfl | rfl

  · refine ⟨_, strip_core H hK path0 ?_ ?_ hodd
      (by decide) (by decide +kernel) (by decide)⟩
    · rw [sigma0]
      decide +kernel
    · rw [sigma0]
      decide +kernel

  · refine ⟨_, strip_core H hK path1 ?_ ?_ hodd
      (by decide) (by decide +kernel) (by decide)⟩
    · rw [sigma1]
      decide +kernel
    · rw [sigma1]
      decide +kernel

end Erdos1052.ForcedCore
