import Mathlib

/-!
# Arithmetic progressions in the witness search for Erdős problem 396

Fix a positive seed window ending at b. Its descending product D divides the central
binomial coefficient throughout a suitable arithmetic progression. On that progression
each term of the new window has exactly its original valuation at every prime of D.
Nevertheless, for every prime p greater than twice the modulus there is an endpoint
in the progression divisible by p whose central binomial coefficient is coprime to p.

For the length-18 search, take b = 20021368432952100 and k = 17 in
`repaired_window_with_fresh_failure`. This seed is one past Justin Dehorty's length-17
witness recorded at https://oeis.org/A375077. The specific repair question came from
@NotoriousPyro's Left to Solve plan #194542, followed by their numerical repairs
#194991 and #195959. @AlfredMelson's note #189126 considered the special residue -1.
The large-prime test at offset zero is a special case of @hafidh561's observation
in note #189984. The results here concern all positive seed windows. The length-18 witness is open.
-/

namespace Erdos396.SeedLifts

theorem large_prime_no_carry {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (hpc : 2 * c < p) :
    ¬p ∣ (c * p).centralBinom := by
  have hpos : 0 < c * p := Nat.mul_pos hc hp.pos
  have hs : c * p + c * p < p ^ 2 := by
    calc
      _ = (2 * c) * p := by ring
      _ < p * p := Nat.mul_lt_mul_of_pos_right hpc hp.pos
      _ = p ^ 2 := by ring
  have hb : Nat.log p (c * p + c * p) < 2 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hs
  have hz : (c * p).centralBinom.factorization p = 0 := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
    have hi : Finset.Ico (1 : ℕ) 2 = {1} := by decide
    simp [hi, hp.pos]
  intro h
  have := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) h
  omega

private theorem offset_dvd_desc {b j k : ℕ} (hj : j ≤ k) :
    b - j ∣ b.descFactorial (k + 1) := by
  induction k with
  | zero =>
    have := Nat.le_zero.mp hj
    subst j
    simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact (ih (by omega)).trans (dvd_mul_left _ _)
    · exact dvd_mul_right _ _

/-- Every prime greater than twice the modulus gives an obstruction in the first M multiples of p. -/
theorem failure_from_each_large_prime (a M k p : ℕ) (hM : 0 < M) (hp : p.Prime)
    (hlarge : 2 * M < p) :
    ∃ n : ℕ, p ≤ n ∧ n ≤ M * p ∧ n ≡ a [MOD M] ∧ p ∣ n ∧
      ¬p ∣ n.centralBinom ∧ ¬n.descFactorial (k + 1) ∣ n.centralBinom := by
  have hco : M.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd hM h; omega)).symm
  -- CRT gives a nonnegative representative of the opposite residue.
  -- Taking its complement in M*p gives a positive endpoint even when a = 0.
  let z := Nat.chineseRemainder hco (M - a % M) 0
  have hz : (z : ℕ) < M * p := Nat.chineseRemainder_lt_mul hco _ _ hM.ne' hp.ne_zero
  let n := M * p - z
  have hn : 0 < n := Nat.sub_pos_of_lt hz
  have hu : n ≤ M * p := Nat.sub_le _ _
  have hr : n ≡ a [MOD M] := by
    have hms : M * p ≡ M [MOD M] :=
      (dvd_mul_right M p).modEq_zero_nat.trans (dvd_refl M).zero_modEq_nat
    have h := hms.sub hz.le (Nat.sub_le M (a % M)) z.prop.1
    have ha : M - (M - a % M) = a % M := by have := Nat.mod_lt a hM; omega
    rw [ha] at h
    exact h.trans (Nat.mod_modEq a M)
  have hpn : p ∣ n := Nat.dvd_sub (dvd_mul_left p M) (Nat.modEq_zero_iff_dvd.mp z.prop.2)
  obtain ⟨c, hc⟩ := hpn
  have hpn : p ∣ n := ⟨c, hc⟩
  have hnc : n = c * p := by simpa [Nat.mul_comm] using hc
  have hcpos : 0 < c := by
    by_contra! h
    simp [show c = 0 by omega] at hnc
    omega
  have hcM : c ≤ M := le_of_mul_le_mul_right (hnc ▸ hu) hp.pos
  have hbad : ¬p ∣ n.centralBinom := hnc ▸ large_prime_no_carry hcpos hp (by omega)
  have hwindow : n ∣ n.descFactorial (k + 1) := by
    simpa using (offset_dvd_desc (b := n) (j := 0) (Nat.zero_le k))
  exact ⟨n, Nat.le_of_dvd hn hpn, hu, hr, hpn, hbad, fun h => hbad (hpn.trans (hwindow.trans h))⟩

/-- Bertrand's postulate gives a finite search bound for a fresh-prime failure in every class. -/
theorem failures_in_every_class (a M k B : ℕ) (hM : M ≠ 0) :
    ∃ n p : ℕ, B < n ∧ n ≤ M * (2 * max B (2 * M)) ∧ n ≡ a [MOD M] ∧ p.Prime ∧ B < p ∧
      p ∣ n ∧ ¬p ∣ n.centralBinom ∧ ¬n.descFactorial (k + 1) ∣ n.centralBinom := by
  have hT : 0 < max B (2 * M) := lt_of_lt_of_le (by omega) (le_max_right _ _)
  obtain ⟨p, hp, hlarge, hu⟩ := Nat.exists_prime_lt_and_le_two_mul _ hT.ne'
  have hBp := (le_max_left _ _).trans_lt hlarge
  obtain ⟨n, hpn, hn, hres, hdvd, hbad, hwin⟩ :=
    failure_from_each_large_prime a M k p (Nat.pos_of_ne_zero hM) hp
      ((le_max_right _ _).trans_lt hlarge)
  exact ⟨n, p, hBp.trans_le hpn, hn.trans (Nat.mul_le_mul_left _ hu),
    hres, hp, hBp, hdvd, hbad, hwin⟩

/-- A list of distinct successful carry indices suffices, without evaluating the binomial. -/
theorem power_dvd_of_carry_set {n p e : ℕ} (hp : p.Prime) (C : Finset ℕ)
    (hc : ∀ i ∈ C, 0 < i ∧ p ^ i ≤ n % p ^ i + n % p ^ i) (he : e ≤ C.card) :
    p ^ e ∣ n.centralBinom := by
  let b := Nat.log p (n + n) + C.sup id + 1
  have hb : Nat.log p (n + n) < b := by dsimp [b]; omega
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  refine he.trans (Finset.card_le_card ?_)
  intro i hi
  have hle : i ≤ C.sup id := Finset.le_sup (f := id) hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(hc i hi).1, by dsimp [b]; omega⟩,
    (hc i hi).2⟩

private theorem carry_of_dvd_shift {n c m : ℕ} (hc : 0 < c) (hm : 2 * c ≤ m)
    (h : m ∣ n + c) : m ≤ n % m + n % m := by
  have hr : n ≡ m - c [MOD m] := by
    apply Nat.ModEq.add_right_cancel' c
    rw [Nat.sub_add_cancel (by omega : c ≤ m)]
    exact h.modEq_zero_nat.trans (dvd_refl m).zero_modEq_nat
  change n % m = (m - c) % m at hr
  rw [Nat.mod_eq_of_lt (by omega : m - c < m)] at hr
  omega

/-- Divisibility by a prescribed D is forced near each negative integer -c. -/
theorem dvd_centralBinom_of_shift {n c D : ℕ} (hc : 0 < c) (hD : 0 < D)
    (hshift : D ^ (Nat.log 2 (2 * c) + 1 + Nat.log 2 D) ∣ n + c) :
    D ∣ n.centralBinom := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpe
  rcases eq_or_ne e 0 with rfl | he
  · simp
  let s := Nat.log 2 (2 * c) + 1
  have hpD : p ∣ D := (dvd_pow_self p he).trans hpe
  have htwo : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le _
  have heD : e ≤ Nat.log 2 D :=
    Nat.le_log_of_pow_le (by decide) (htwo.trans (Nat.le_of_dvd hD hpe))
  -- For each of these e levels, n has residue p^i - c, so doubling n carries.
  apply power_dvd_of_carry_set hp (Finset.Ico s (s + e))
  · intro i hi
    obtain ⟨hsi, hie⟩ := Finset.mem_Ico.mp hi
    have hi0 : 0 < i := by dsimp [s] at hsi; omega
    have hpow : 2 * c < 2 ^ i := Nat.lt_pow_of_log_lt (by decide) (by dsimp [s] at hsi; omega)
    have hpi : 2 * c ≤ p ^ i := hpow.le.trans (Nat.pow_le_pow_left hp.two_le _)
    have hid : p ^ i ∣ D ^ (Nat.log 2 (2 * c) + 1 + Nat.log 2 D) :=
      pow_dvd_pow_of_dvd_of_le hpD (by dsimp [s] at hie; omega)
    exact ⟨hi0, carry_of_dvd_shift hc hpi (hid.trans hshift)⟩
  · simp

/-- Every progression has a subprogression on which all central binomials are divisible by D. -/
theorem repair_in_every_class (a M D : ℕ) (hM : 0 < M) (hD : 0 < D) :
    ∃ r L : ℕ, 0 < L ∧ M ∣ L ∧
      ∀ n : ℕ, n ≡ r [MOD L] → n ≡ a [MOD M] ∧ D ∣ n.centralBinom := by
  let c := M - a % M
  have hrem := Nat.mod_lt a hM
  have hc : 0 < c := by dsimp [c]; omega
  have hcM : c ≤ M := Nat.sub_le _ _
  let t := D ^ (Nat.log 2 (2 * c) + 1 + Nat.log 2 D)
  let L := M * t
  have ht : 0 < t := pow_pos hD _
  have hL : 0 < L := Nat.mul_pos hM ht
  have hML : M ∣ L := dvd_mul_right _ _
  have htL : t ∣ L := dvd_mul_left _ _
  have hcL : c ≤ L := hcM.trans (Nat.le_of_dvd hL hML)
  refine ⟨L - c, L, hL, hML, ?_⟩
  intro n hn
  have hnL : L ∣ n + c := by
    have h := hn.add_right c
    rw [Nat.sub_add_cancel hcL] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (dvd_refl L).modEq_zero_nat)
  have haM : M ∣ a % M + c := by
    have ha : a % M + c = M := by dsimp [c]; omega
    rw [ha]
  exact ⟨(Nat.ModEq.add_right_cancel' c ((hML.trans hnL).modEq_zero_nat.trans
    haM.zero_modEq_nat)).trans (Nat.mod_modEq a M), dvd_centralBinom_of_shift hc hD (htL.trans hnL)⟩

private theorem descFactorial_congr {n b M k : ℕ} (hn : k ≤ n) (hb : k ≤ b)
    (h : n ≡ b [MOD M]) : n.descFactorial k ≡ b.descFactorial k [MOD M] := by
  induction k with
  | zero => exact Nat.ModEq.rfl
  | succ k ih =>
    simp only [Nat.descFactorial_succ]
    exact (h.sub_right (by omega : k ≤ n) (by omega : k ≤ b)).mul (ih (by omega) (by omega))

/-- In this progression, every old term keeps its exact valuation at every old prime.
The central binomial supplies the entire seed denominator on the same progression. -/
theorem repair_window_class (b k : ℕ) (hb : k + 1 ≤ b) :
    let D := b.descFactorial (k + 1)
    ∃ r L : ℕ, 0 < L ∧ ∀ n : ℕ, k + 1 ≤ n → n ≡ r [MOD L] →
      D ∣ n.centralBinom ∧ Nat.gcd (D ^ 2) (n.descFactorial (k + 1)) = D ∧
        ∀ j ≤ k, Nat.gcd (D ^ 2) (n - j) = b - j := by
  let D := b.descFactorial (k + 1)
  have hD : 0 < D := Nat.descFactorial_pos.mpr hb
  have hsq : D ∣ D ^ 2 := dvd_pow_self D (by decide : 2 ≠ 0)
  obtain ⟨r, L, hL, _, hrepair⟩ := repair_in_every_class b (D ^ 2) D (pow_pos hD _) hD
  refine ⟨r, L, hL, ?_⟩
  intro n hn hres
  obtain ⟨hbase, hbinom⟩ := hrepair n hres
  refine ⟨hbinom, ?_, ?_⟩
  · rw [Nat.gcd_comm, (descFactorial_congr hn hb hbase).gcd_eq, Nat.gcd_eq_left hsq]
  · intro j hj
    have hterm := hbase.sub_right (by omega : j ≤ n) (by omega : j ≤ b)
    rw [Nat.gcd_comm, hterm.gcd_eq, Nat.gcd_eq_left ((offset_dvd_desc hj).trans hsq)]

/-- Arbitrarily far along the repaired progression, a new prime still excludes the endpoint. -/
theorem repaired_window_with_fresh_failure (b k B : ℕ) (hb : k + 1 ≤ b) :
    let D := b.descFactorial (k + 1)
    ∃ n p : ℕ, B < n ∧ p.Prime ∧ max B D < p ∧ p ∣ n ∧ ¬p ∣ n.centralBinom ∧
      D ∣ n.centralBinom ∧ Nat.gcd (D ^ 2) (n.descFactorial (k + 1)) = D ∧
      (∀ j ≤ k, Nat.gcd (D ^ 2) (n - j) = b - j) ∧
      ¬n.descFactorial (k + 1) ∣ n.centralBinom := by
  let D := b.descFactorial (k + 1)
  obtain ⟨r, L, hL, hrepair⟩ := repair_window_class b k hb
  obtain ⟨n, p, hn, _, hres, hp, hlarge, hpn, hpc, hbad⟩ :=
    failures_in_every_class r L k (max (max B D) b) hL.ne'
  have hnb : b ≤ n := (le_max_right _ _).trans hn.le
  obtain ⟨hbinom, hg, hterms⟩ := hrepair n (hb.trans hnb) hres
  exact ⟨n, p, ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hn,
    hp, (le_max_left _ _).trans_lt hlarge, hpn, hpc, hbinom, hg, hterms, hbad⟩

end Erdos396.SeedLifts
