import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H4_R1
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Credit: @manolosake

Alice sends a vacuum mode and keeps her original register. Bob reads
and discards the received photon number. The hidden gain and this
public record coincide, leaving a scaled copy of the original amplitude
on every nonzero branch. The squared scales form a geometric law.
-/

open OMA.S_quadratic_two_way_capacity_additive_gaussian_noise

private noncomputable def route (a : ℕ → ℕ × ℕ) (ha : Function.Injective a) :
    Instrument where
  entry r b i := if (r,b) = a i then 1 else 0
  complete := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      apply (hasSum_ite_eq (a i) (1 : ℂ)).congr_fun
      intro z
      by_cases hz : z = a i <;> simp [hz]
    · rw [if_neg h]
      apply hasSum_zero.congr_fun
      intro z
      by_cases hi : z = a i
      · have hj : z ≠ a j := fun hz => h (ha (hi.symm.trans hz))
        simp [hj]
      · simp [hi]

private noncomputable def prepare : Instrument :=
  route (fun i => (0, Nat.pair i 0)) (by
    intro i j h
    have e : Nat.pair i 0 = Nat.pair j 0 := congrArg Prod.snd h
    exact (Nat.pair_eq_pair.mp e).1)

private noncomputable def readPhoton : Instrument :=
  route (fun i => (Nat.unpair i).swap) (by
    intro i j h
    exact Nat.pairEquiv.symm.injective (Prod.swap_injective h))

private lemma insert_vacuum (r a k b : ℕ) (ψ : Amplitude) :
    onAlice prepare r ψ (Nat.pair a k) b = if r = 0 ∧ k = 0 then ψ a b else 0 := by
  unfold onAlice
  rw [tsum_eq_single a]
  · simp [prepare, route, Nat.pair_eq_pair]
  · intro i hi
    simp [prepare, route, Nat.pair_eq_pair, Ne.symm hi]

private lemma read_mode (r a b : ℕ) (ψ : Amplitude) :
    onBob readPhoton r ψ a b = ψ a (Nat.pair b r) := by
  unfold onBob
  rw [tsum_eq_single (Nat.pair b r)]
  · simp [readPhoton, route]
  · intro i hi
    have miss : (r,b) ≠ (Nat.unpair i).swap := by
      intro h
      have eq : (b,r) = Nat.unpair i := congrArg Prod.swap h
      exact hi (by rw [← Nat.pair_unpair i, ← eq])
    simp [readPhoton, route, miss]

private lemma branch (t : ℝ) (r l g h : ℕ) (ψ : Amplitude) :
    onBob readPhoton h (throughChannel t l g (onAlice prepare r ψ)) =
      if r = 0 ∧ l = 0 ∧ h = g then
        (fun a b => (coefficient t 0 g 0 : ℂ) * ψ a b) else 0 := by
  funext a b
  rw [read_mode]
  simp only [throughChannel, Nat.unpair_pair]
  by_cases e : r = 0 ∧ l = 0 ∧ h = g
  · obtain ⟨rfl,rfl,rfl⟩ := e
    simp [insert_vacuum]
  · rw [if_neg e]
    by_cases ge : g ≤ h
    · have hz : ¬ (r = 0 ∧ h-g+l = 0) := by omega
      simp only [if_pos ge, insert_vacuum, if_neg hz, mul_zero, Pi.zero_apply]
    · simp [ge]

private lemma scale (d : ℕ) (ψ : Amplitude) (x : ℝ) :
    bellOverlap d (fun a b => (x : ℂ) * ψ a b) = x^2 * bellOverlap d ψ := by
  unfold bellOverlap
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  rw [← Finset.mul_sum, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_div_assoc]

private lemma vacuum_law (t : ℝ) (ht : 0 < t) :
    HasSum (fun g : ℕ => (coefficient t 0 g 0)^2) 1 := by
  have hr : t / (1+t) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs := (hasSum_geometric_of_lt_one (by positivity) hr).mul_right (1/(1+t))
  have total : (1-t/(1+t))⁻¹ * (1/(1+t)) = 1 := by
    rw [show 1-t/(1+t) = 1/(1+t) by field_simp; ring]
    exact inv_mul_cancel₀ (by positivity)
  rw [total] at hs
  apply hs.congr_fun
  intro g
  unfold coefficient
  rw [Real.sq_sqrt (by positivity)]
  simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one,
    one_mul, mul_zero, div_pow, pow_succ]
  field_simp

private lemma empty (d : ℕ) : bellOverlap d 0 = 0 := by
  simp [bellOverlap]

theorem OMA.solution : OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H4_R1.H1 := by
  intro t d m ht
  induction m with
  | zero => exact .finish
  | succ m ih =>
    have op := Protocol.alice prepare _ (fun _ =>
      Protocol.transmit _ (Protocol.bob readPhoton _ (fun _ => ih)))
    suffices eq : (fun ψ => ∑' r : ℕ, ∑' z : ℕ × ℕ, ∑' h : ℕ,
        bellOverlap d (onBob readPhoton h (throughChannel t z.1 z.2 (onAlice prepare r ψ)))) =
        bellOverlap d by
      rw [eq] at op
      exact op
    funext ψ
    rw [tsum_eq_single 0]
    · let addr : ℕ → ℕ × ℕ := fun g => (0,g)
      have inj : Function.Injective addr := fun _ _ e => congrArg Prod.snd e
      apply HasSum.tsum_eq
      refine (inj.hasSum_iff ?_).mp ?_
      · rintro ⟨l,g⟩ miss
        have hl : l ≠ 0 := by
          intro e
          exact miss ⟨g, Prod.ext e.symm rfl⟩
        simp [branch, hl, empty]
      · have law := (vacuum_law t ht).mul_right (bellOverlap d ψ)
        rw [one_mul] at law
        apply law.congr_fun
        intro g
        simp only [Function.comp_apply, addr]
        rw [tsum_eq_single g]
        · simp [branch, scale]
        · intro h hh
          simp [branch, hh, empty]
    · intro r hr
      simp [branch, hr, empty]
