import research.erdos1052.WindowNumerics
import research.erdos1052.ShortResidual
import research.erdos1052.ForestCertificate

/-!
# Checking all-exponent fixed-core classifications

A sparse parent profile bounds all exponents from eight onward. For each
smaller exponent a forced-prime trace gives either a capacity contradiction,
a saturated power of two, excessive abundancy, or the exact support of 90.
-/

namespace Erdos1052.ForcedCore

inductive ShortReason where
  | prime (p : ℕ)
  | twos
  | excess
  | exactSupport
deriving Repr

structure ShortCase where
  forced : List ℕ
  reason : ShortReason
deriving Repr

structure WindowRecord where
  core : ℕ
  factors : List ℕ
  forced : List ℕ
  spare : List ℕ
  twos : ℕ
  weights : List ParentWeight
  short : List ShortCase
deriving Repr

def WindowRecord.listSigma (t : WindowRecord) : ℕ :=
  ∏ p ∈ t.factors.toFinset, (1 + p ^ t.factors.count p)

def WindowRecord.largeOK (t : WindowRecord) : Bool :=
  let D := t.forced.toFinset
  grow t.core t.listSigma ∅ t.forced && profileOK (permittedParent t.core D) t.weights &&
    decide (0 < t.spare.prod ∧ 2^t.twos*(2*t.core*supportProd D) =
      t.spare.prod*(t.listSigma*shifts D) ∧
      257*(2:ℚ)^t.twos*windowCap t.core D t.spare t.weights < 256*(t.spare.prod:ℚ))

def WindowRecord.smallOK (t : WindowRecord) (a : ℕ) (s : ShortCase) : Bool :=
  let D := s.forced.toFinset
  let n := (2^a+1)*t.listSigma
  let E := n*shifts D
  let B := shortRight a t.core D
  grow t.core n ∅ s.forced && match s.reason with
    | .prime p => trialPrime p && decide (p ≠ 2 ∧ p^((if p ∣ t.core then t.factors.count p else 1)+1) ∣ E)
    | .twos => decide (2^(a+1) ∣ E ∧ E ≠ B)
    | .excess => decide (B < E)
    | .exactSupport => decide (E=B ∧ a=1 ∧ t.core=9 ∧ D={5})

def WindowRecord.caseAt (t : WindowRecord) (i : ℕ) : ShortCase :=
  t.short[i]?.getD ⟨[], .excess⟩

def WindowRecord.valid (t : WindowRecord) : Bool :=
  t.factors.all trialPrime && decide (t.factors.prod = t.core) && t.spare.all trialPrime &&
    t.largeOK && (List.range 7).all (fun i => t.smallOK (i+1) (t.caseAt i))

/-- A sparse profile may also exclude primes known to be absent by hypothesis. -/
theorem profile_gap_impossible {a c b : ℕ} {S D F : Finset ℕ} {spare : List ℕ}
    {weights : List ParentWeight} (H : Completion a c S) (ha : 8 ≤ a) (hodd : ∀ q ∈ S, q ≠ 2)
    (hD : D ⊆ S) (hF : ∀ q ∈ S \ D, q ∉ F) (hsp : spare.all trialPrime = true)
    (hprof : profileOK (permittedParent c F) weights = true) (hp : 0 < spare.prod)
    (hb : 2^b*(2*c*supportProd D) = spare.prod*(sigma c*shifts D))
    (hgap : 257*(2:ℚ)^b*windowCap c F spare weights < 256*(spare.prod:ℚ)) : False := by
  let T := S\D
  let w := profileWeight weights
  let A := smallMersennes.filter fun q => ¬q ∣ c ∧ q ∉ F
  have hx := strip_forced_balance H hD hb
  have hd : shifts T ∣ 2^a*spare.prod*supportProd T := hx ▸ dvd_mul_left _ _
  have sub : T ⊆ S := Finset.sdiff_subset
  have hpr (q : ℕ) (h : q ∈ T) := (H.primes q (sub h)).1
  have bound := weighted_terminal_bound w (fun q => (profile_bounds hprof q).1)
    (fun q => (profile_bounds hprof q).2) hp.ne' (fun q h => ⟨hpr q h, hodd q (sub h)⟩)
    (fun q h _ pr ho hr => profile_child hprof (hpr q h) (hodd q (sub h)) pr ho hr
      (permittedParent_of_prime (hpr q h) (H.primes q (sub h)).2 (hF q h)))
    hd (A := A)
    (fun q h => by have hq := (Finset.mem_filter.mp h).1; simp [smallMersennes] at hq; omega)
    (fun q h hq => Finset.mem_filter.mpr ⟨hq, (H.primes q (sub h)).2, (hF q h)⟩)
  have hfact : primeWeightProduct w spare.prod = (spare.map w).prod := by
    have perm := Nat.primeFactorsList_unique rfl (fun p hp =>
      trialPrime_sound (List.all_eq_true.mp hsp p hp))
    exact (perm.symm.map w).prod_eq
  have hu : (∏ q ∈ T, abundance q) ≤ windowCap c F spare weights := by
    simpa only [windowCap, hfact, A, w, mul_assoc] using bound
  apply residual_gap_false (L := 256) hp (fun q h => (hpr q h).pos) ?_ hu hx ?_
  · exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) ha : 256 ≤ 2^a)
  · convert hgap using 1 <;> norm_num

private theorem large_sound {a : ℕ} {S : Finset ℕ} (t : WindowRecord)
    (H : Completion a t.core S) (ha : 8 ≤ a) (hodd : ∀ q ∈ S, q ≠ 2)
    (he : sigma t.core = t.listSigma) (hsp : t.spare.all trialPrime = true)
    (h : t.largeOK = true) : False := by
  simp only [WindowRecord.largeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hg, hprof⟩, hp, hb, hgap⟩ := h
  let D := t.forced.toFinset
  have hD : D ⊆ S := grow_sound H (one_dvd (2^a+1)) (Finset.empty_subset _)
    (by simpa [he] using hg)
  exact profile_gap_impossible H ha hodd hD (fun q h => (Finset.mem_sdiff.mp h).2)
    hsp hprof hp (by simpa only [he] using hb) hgap

theorem WindowRecord.small_classify {a : ℕ} {S : Finset ℕ} (t : WindowRecord) (s : ShortCase)
    (H : Completion a t.core S) (hc : Odd t.core) (hodd : ∀ q ∈ S, q ≠ 2)
    (he : sigma t.core = t.listSigma) (hcount : ∀ p, t.factors.count p = t.core.factorization p)
    (h : t.smallOK a s = true) : a=1 ∧ t.core=9 ∧ S={5} := by
  let D := s.forced.toFinset
  simp only [WindowRecord.smallOK, Bool.and_eq_true] at h
  obtain ⟨hg, h⟩ := h
  have hD : D ⊆ S := grow_sound H (dvd_refl (2^a+1)) (Finset.empty_subset _)
    (by simpa only [he] using hg)
  cases hs : s.reason with
  | prime p =>
    simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (seed_odd_budget H hD (dvd_refl (2^a+1)) (trialPrime_sound h.1) h.2.1
      (by simpa only [he, ← hcount p] using h.2.2)).elim
  | twos =>
    simp only [hs, decide_eq_true_eq] at h
    have hv : 2^(a+1) ∣ shortLeft a t.core D := by simpa only [shortLeft, he] using h.1
    exact (h.2 (by simpa only [shortLeft, he] using short_two_saturated H hc hodd hD hv)).elim
  | excess =>
    simp only [hs, decide_eq_true_eq] at h
    exact (short_excess H hD (by simpa only [shortLeft, he] using h)).elim
  | exactSupport =>
    simp only [hs, decide_eq_true_eq] at h
    have hsd := short_exact H hD (by simpa only [shortLeft, he] using h.1)
    exact ⟨h.2.1, h.2.2.1, hsd.trans h.2.2.2⟩

theorem WindowRecord.classify {a : ℕ} {S : Finset ℕ} (t : WindowRecord) (hv : t.valid = true)
    (H : Completion a t.core S) (ha : 0 < a) (hc : Odd t.core) (hodd : ∀ q ∈ S, q ≠ 2) :
    a=1 ∧ t.core=9 ∧ S={5} := by
  simp only [WindowRecord.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hf, hprod⟩, hsp⟩, hl⟩, hs⟩ := hv
  have he := sigma_from_factors t.factors hprod hf
  by_cases h8 : 8 ≤ a
  · exact (large_sound t H h8 hodd he hsp hl).elim
  · have h := List.all_eq_true.mp hs (a-1) (List.mem_range.mpr (by omega))
    rw [show a-1+1=a by omega] at h
    apply WindowRecord.small_classify t _ H hc hodd he _ h
    intro p
    rw [← Nat.primeFactorsList_count_eq]
    exact (Nat.primeFactorsList_unique hprod
      (fun p hp => trialPrime_sound (List.all_eq_true.mp hf p hp))).count_eq _

end Erdos1052.ForcedCore
