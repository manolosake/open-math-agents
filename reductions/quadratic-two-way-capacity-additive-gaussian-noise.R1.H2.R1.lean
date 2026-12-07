import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R1
import Mathlib.Tactic.Choose

/-!
Credit: @manolosake
Reduce monotonicity to a local isometry and a one-use composition identity.
The latter is restricted to an invariant set of physical branch amplitudes.
The additional outcomes are ignored, including in the continuation after
the hidden environment indices of the real transmission.
-/

namespace OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1_H2_R1

open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise

/-- Bob implements the additive channel on the newly received mode.
The other component of the paired index is his retained memory. -/
def H1 : Prop :=
  ∀ t : ℝ, 0 < t → ∃ K : Instrument, K.entry =
    fun (r b i : ℕ) =>
        let z := Nat.unpair r
        let u := Nat.unpair i
        if z.1 ≤ u.2 ∧ b = Nat.pair u.1 (u.2 - z.1 + z.2) then
          (coefficient t z.1 z.2 (u.2 - z.1) : ℂ)
        else 0

/-- Gaussian convolution for a single use and any physical continuation.
The invariant set can be taken to be square-summable amplitudes. -/
def H2 : Prop :=
  ∀ x y : ℝ, 0 < x → x < y → y < 1 →
    let t := y - x
    ∀ K : Instrument, K.entry = (fun (r b i : ℕ) =>
        let z := Nat.unpair r
        let u := Nat.unpair i
        if z.1 ≤ u.2 ∧ b = Nat.pair u.1 (u.2 - z.1 + z.2) then
          (coefficient t z.1 z.2 (u.2 - z.1) : ℂ)
        else 0) →
    ∃ S : Amplitude → Prop, S initial ∧
      (∀ (J : Instrument) (r : ℕ) (ψ : Amplitude), S ψ → S (onAlice J r ψ)) ∧
      (∀ (J : Instrument) (r : ℕ) (ψ : Amplitude), S ψ → S (onBob J r ψ)) ∧
      (∀ (l g : ℕ) (ψ : Amplitude), S ψ → S (throughChannel (1-y) l g ψ)) ∧
      ∀ (d n : ℕ) (f : Amplitude → ℝ), Protocol (1-x) d n f →
        ∀ ψ, S ψ →
        (∑' z : ℕ × ℕ, f (throughChannel (1-x) z.1 z.2 ψ)) =
          ∑' z : ℕ × ℕ, ∑' r, f (onBob K r (throughChannel (1-y) z.1 z.2 ψ))

theorem main : H1 → H2 → OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1.H2 := by
  intro instrument compose x y hx hxy hy
  rcases hxy.eq_or_lt with h | h
  · exact h ▸ le_rfl
  obtain ⟨K, hK⟩ := instrument (y-x) (sub_pos.mpr h)
  obtain ⟨S, start, left, right, send, law⟩ := compose x y hx h hy K hK
  have simulate : ∀ (d n : ℕ) (f : Amplitude → ℝ), Protocol (1-x) d n f →
      ∃ g, Protocol (1-y) d n g ∧ ∀ ψ, S ψ → f ψ = g ψ := by
    intro d n f protocol
    induction protocol with
    | finish => exact ⟨_, .finish, fun _ _ => rfl⟩
    | alice J a _ ih =>
      choose b hb he using ih
      refine ⟨_, .alice J b hb, ?_⟩
      intro ψ hψ
      exact tsum_congr fun r => he r _ (left J r ψ hψ)
    | bob J a _ ih =>
      choose b hb he using ih
      refine ⟨_, .bob J b hb, ?_⟩
      intro ψ hψ
      exact tsum_congr fun r => he r _ (right J r ψ hψ)
    | transmit a ha ih =>
      obtain ⟨b, hb, he⟩ := ih
      refine ⟨_, .transmit _ (.bob K (fun _ => b) (fun _ => hb)), ?_⟩
      intro ψ hψ
      refine (law _ _ a ha ψ hψ).trans ?_
      exact tsum_congr fun z => tsum_congr fun r =>
        he _ (right K r _ (send z.1 z.2 ψ hψ))
  apply sSup_le_sSup
  rintro v ⟨R, ⟨hR, a, legal, converges⟩, rfl⟩
  choose b hb he using fun n => simulate _ n (a n) (legal n)
  refine ⟨R, ⟨hR, b, hb, ?_⟩, rfl⟩
  have eq : (fun n => a n initial) = fun n => b n initial :=
    funext fun n => he n _ start
  rw [← eq]
  exact converges

end OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R1_H2_R1
