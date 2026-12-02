import OMAReductions.R_oeis_a220091_R1

/-! This is the finite step of @gblacher2's reduction of Zhi-Wei Sun's
conjecture. OEIS A220091 records numerical checks up to 10^7. The witnesses
below were found independently and all four primes are proved in Lean. -/

private def Represented (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6*q-1).Prime ∧ (6*q+1).Prime ∧
    n = p + q + (n % 2) * q

private theorem rows_4035 (k : ℕ) (hl : 4035 ≤ k) (hu : k ≤ 4044) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8053, 17, by norm_num⟩
  · exact ⟨8069, 3, by norm_num⟩
  · exact ⟨8069, 5, by norm_num⟩
  · exact ⟨8069, 7, by norm_num⟩
  · exact ⟨7681, 397, by norm_num⟩
  · exact ⟨7487, 593, by norm_num⟩
  · exact ⟨8059, 23, by norm_num⟩
  · exact ⟨8081, 3, by norm_num⟩
  · exact ⟨8081, 5, by norm_num⟩
  · exact ⟨8081, 7, by norm_num⟩

private theorem rows_4045 (k : ℕ) (hl : 4045 ≤ k) (hu : k ≤ 4054) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8087, 3, by norm_num⟩
  · exact ⟨8089, 3, by norm_num⟩
  · exact ⟨8089, 5, by norm_num⟩
  · exact ⟨8093, 3, by norm_num⟩
  · exact ⟨8093, 5, by norm_num⟩
  · exact ⟨8093, 7, by norm_num⟩
  · exact ⟨7789, 313, by norm_num⟩
  · exact ⟨8101, 3, by norm_num⟩
  · exact ⟨8101, 5, by norm_num⟩
  · exact ⟨8101, 7, by norm_num⟩

private theorem rows_4055 (k : ℕ) (hl : 4055 ≤ k) (hu : k ≤ 4064) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8093, 17, by norm_num⟩
  · exact ⟨8089, 23, by norm_num⟩
  · exact ⟨8111, 3, by norm_num⟩
  · exact ⟨8111, 5, by norm_num⟩
  · exact ⟨8111, 7, by norm_num⟩
  · exact ⟨8117, 3, by norm_num⟩
  · exact ⟨8117, 5, by norm_num⟩
  · exact ⟨8117, 7, by norm_num⟩
  · exact ⟨8123, 3, by norm_num⟩
  · exact ⟨8123, 5, by norm_num⟩

private theorem rows_4065 (k : ℕ) (hl : 4065 ≤ k) (hu : k ≤ 4074) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8123, 7, by norm_num⟩
  · exact ⟨7759, 373, by norm_num⟩
  · exact ⟨8117, 17, by norm_num⟩
  · exact ⟨8089, 47, by norm_num⟩
  · exact ⟨7741, 397, by norm_num⟩
  · exact ⟨8123, 17, by norm_num⟩
  · exact ⟨8039, 103, by norm_num⟩
  · exact ⟨7237, 907, by norm_num⟩
  · exact ⟨8123, 23, by norm_num⟩
  · exact ⟨8101, 47, by norm_num⟩

private theorem rows_4075 (k : ℕ) (hl : 4075 ≤ k) (hu : k ≤ 4084) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8147, 3, by norm_num⟩
  · exact ⟨8147, 5, by norm_num⟩
  · exact ⟨8147, 7, by norm_num⟩
  · exact ⟨8053, 103, by norm_num⟩
  · exact ⟨8111, 47, by norm_num⟩
  · exact ⟨8053, 107, by norm_num⟩
  · exact ⟨8059, 103, by norm_num⟩
  · exact ⟨8161, 3, by norm_num⟩
  · exact ⟨8161, 5, by norm_num⟩
  · exact ⟨8161, 7, by norm_num⟩

private theorem rows_4085 (k : ℕ) (hl : 4085 ≤ k) (hu : k ≤ 4094) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8167, 3, by norm_num⟩
  · exact ⟨8167, 5, by norm_num⟩
  · exact ⟨8171, 3, by norm_num⟩
  · exact ⟨8171, 5, by norm_num⟩
  · exact ⟨8171, 7, by norm_num⟩
  · exact ⟨7867, 313, by norm_num⟩
  · exact ⟨8179, 3, by norm_num⟩
  · exact ⟨8179, 5, by norm_num⟩
  · exact ⟨8179, 7, by norm_num⟩
  · exact ⟨8171, 17, by norm_num⟩

private theorem rows_4095 (k : ℕ) (hl : 4095 ≤ k) (hu : k ≤ 4104) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8167, 23, by norm_num⟩
  · exact ⟨8089, 103, by norm_num⟩
  · exact ⟨8191, 3, by norm_num⟩
  · exact ⟨8191, 5, by norm_num⟩
  · exact ⟨8191, 7, by norm_num⟩
  · exact ⟨8093, 107, by norm_num⟩
  · exact ⟨8179, 23, by norm_num⟩
  · exact ⟨8101, 103, by norm_num⟩
  · exact ⟨8069, 137, by norm_num⟩
  · exact ⟨8191, 17, by norm_num⟩

private theorem rows_4105 (k : ℕ) (hl : 4105 ≤ k) (hu : k ≤ 4114) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨7927, 283, by norm_num⟩
  · exact ⟨8209, 3, by norm_num⟩
  · exact ⟨8209, 5, by norm_num⟩
  · exact ⟨8209, 7, by norm_num⟩
  · exact ⟨8171, 47, by norm_num⟩
  · exact ⟨8117, 103, by norm_num⟩
  · exact ⟨8219, 3, by norm_num⟩
  · exact ⟨8221, 3, by norm_num⟩
  · exact ⟨8221, 5, by norm_num⟩
  · exact ⟨8221, 7, by norm_num⟩

private theorem rows_4115 (k : ℕ) (hl : 4115 ≤ k) (hu : k ≤ 4124) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8123, 107, by norm_num⟩
  · exact ⟨8209, 23, by norm_num⟩
  · exact ⟨8231, 3, by norm_num⟩
  · exact ⟨8233, 3, by norm_num⟩
  · exact ⟨8233, 5, by norm_num⟩
  · exact ⟨8237, 3, by norm_num⟩
  · exact ⟨8237, 5, by norm_num⟩
  · exact ⟨8237, 7, by norm_num⟩
  · exact ⟨8243, 3, by norm_num⟩
  · exact ⟨8243, 5, by norm_num⟩

private theorem rows_4125 (k : ℕ) (hl : 4125 ≤ k) (hu : k ≤ 4134) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8243, 7, by norm_num⟩
  · exact ⟨7879, 373, by norm_num⟩
  · exact ⟨8237, 17, by norm_num⟩
  · exact ⟨8233, 23, by norm_num⟩
  · exact ⟨7681, 577, by norm_num⟩
  · exact ⟨8243, 17, by norm_num⟩
  · exact ⟨7949, 313, by norm_num⟩
  · exact ⟨8161, 103, by norm_num⟩
  · exact ⟨8263, 3, by norm_num⟩
  · exact ⟨8263, 5, by norm_num⟩

private theorem rows_4135 (k : ℕ) (hl : 4135 ≤ k) (hu : k ≤ 4135) :
    Represented (2*k) := by
  interval_cases k
  · exact ⟨8263, 7, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a220091_R1.H1 := by
  intro n hu hc
  change Represented n
  rcases hc with ⟨⟨k, hk⟩, hl⟩ | ⟨_, hl⟩
  · have he : n = 2*k := by omega
    rw [he]
    by_cases h0 : k ≤ 4044
    · exact rows_4035 k (by omega) h0
    by_cases h1 : k ≤ 4054
    · exact rows_4045 k (by omega) h1
    by_cases h2 : k ≤ 4064
    · exact rows_4055 k (by omega) h2
    by_cases h3 : k ≤ 4074
    · exact rows_4065 k (by omega) h3
    by_cases h4 : k ≤ 4084
    · exact rows_4075 k (by omega) h4
    by_cases h5 : k ≤ 4094
    · exact rows_4085 k (by omega) h5
    by_cases h6 : k ≤ 4104
    · exact rows_4095 k (by omega) h6
    by_cases h7 : k ≤ 4114
    · exact rows_4105 k (by omega) h7
    by_cases h8 : k ≤ 4124
    · exact rows_4115 k (by omega) h8
    by_cases h9 : k ≤ 4134
    · exact rows_4125 k (by omega) h9
    exact rows_4135 k (by omega) (by omega)
  · omega
