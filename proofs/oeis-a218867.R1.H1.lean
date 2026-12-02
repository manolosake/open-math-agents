import OMAReductions.R_oeis_a218867_R1

/-! Finite step proposed by @gblacher2 for Zhi-Wei Sun's OEIS A218867.
Sun's OEIS entry includes numerical counts up to 100000. Here an explicit
choice of q for each input lets the kernel verify all four primes and the
defining relation without assuming those counts. -/

open OMA.S_oeis_a218867

private theorem rows_50001 (n : ℕ) (hl : 50001 ≤ n) (hu : n ≤ 50010) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨48413, 397, by norm_num [Counted]⟩
  · exact ⟨50231, 229, by norm_num [Counted]⟩
  · exact ⟨48341, 277, by norm_num [Counted]⟩
  · exact ⟨49811, 193, by norm_num [Counted]⟩
  · exact ⟨49811, 97, by norm_num [Counted]⟩
  · exact ⟨46727, 1093, by norm_num [Counted]⟩
  · exact ⟨48491, 379, by norm_num [Counted]⟩
  · exact ⟨50051, 43, by norm_num [Counted]⟩
  · exact ⟨49787, 37, by norm_num [Counted]⟩
  · exact ⟨49943, 67, by norm_num [Counted]⟩

private theorem rows_50011 (n : ℕ) (hl : 50011 ≤ n) (hu : n ≤ 50020) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49037, 487, by norm_num [Counted]⟩
  · exact ⟨49811, 67, by norm_num [Counted]⟩
  · exact ⟨49121, 223, by norm_num [Counted]⟩
  · exact ⟨50051, 37, by norm_num [Counted]⟩
  · exact ⟨49433, 97, by norm_num [Counted]⟩
  · exact ⟨49787, 229, by norm_num [Counted]⟩
  · exact ⟨49943, 37, by norm_num [Counted]⟩
  · exact ⟨47297, 907, by norm_num [Counted]⟩
  · exact ⟨49943, 19, by norm_num [Counted]⟩
  · exact ⟨50123, 103, by norm_num [Counted]⟩

private theorem rows_50021 (n : ℕ) (hl : 50021 ≤ n) (hu : n ≤ 50030) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49943, 13, by norm_num [Counted]⟩
  · exact ⟨49943, 79, by norm_num [Counted]⟩
  · exact ⟨48677, 673, by norm_num [Counted]⟩
  · exact ⟨49787, 79, by norm_num [Counted]⟩
  · exact ⟨48197, 457, by norm_num [Counted]⟩
  · exact ⟨50123, 97, by norm_num [Counted]⟩
  · exact ⟨43973, 1009, by norm_num [Counted]⟩
  · exact ⟨49121, 907, by norm_num [Counted]⟩
  · exact ⟨49943, 43, by norm_num [Counted]⟩
  · exact ⟨46751, 1093, by norm_num [Counted]⟩

private theorem rows_50031 (n : ℕ) (hl : 50031 ≤ n) (hu : n ≤ 50040) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨44843, 1297, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨49811, 37, by norm_num [Counted]⟩
  · exact ⟨49811, 223, by norm_num [Counted]⟩
  · exact ⟨49481, 277, by norm_num [Counted]⟩
  · exact ⟨49367, 223, by norm_num [Counted]⟩
  · exact ⟨49121, 229, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨48197, 307, by norm_num [Counted]⟩
  · exact ⟨49943, 97, by norm_num [Counted]⟩

private theorem rows_50041 (n : ℕ) (hl : 50041 ≤ n) (hu : n ≤ 50050) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49787, 127, by norm_num [Counted]⟩
  · exact ⟨49463, 193, by norm_num [Counted]⟩
  · exact ⟨48527, 379, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨49787, 43, by norm_num [Counted]⟩
  · exact ⟨49943, 103, by norm_num [Counted]⟩
  · exact ⟨49433, 307, by norm_num [Counted]⟩
  · exact ⟨49811, 79, by norm_num [Counted]⟩
  · exact ⟨48821, 307, by norm_num [Counted]⟩
  · exact ⟨50363, 313, by norm_num [Counted]⟩

private theorem rows_50051 (n : ℕ) (hl : 50051 ≤ n) (hu : n ≤ 50060) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49433, 103, by norm_num [Counted]⟩
  · exact ⟨49943, 109, by norm_num [Counted]⟩
  · exact ⟨49667, 193, by norm_num [Counted]⟩
  · exact ⟨49943, 37, by norm_num [Counted]⟩
  · exact ⟨49787, 67, by norm_num [Counted]⟩
  · exact ⟨50123, 67, by norm_num [Counted]⟩
  · exact ⟨49943, 19, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨49433, 313, by norm_num [Counted]⟩
  · exact ⟨50051, 3, by norm_num [Counted]⟩

private theorem rows_50061 (n : ℕ) (hl : 50061 ≤ n) (hu : n ≤ 50070) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨44273, 1447, by norm_num [Counted]⟩
  · exact ⟨50291, 229, by norm_num [Counted]⟩
  · exact ⟨49481, 97, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨48677, 463, by norm_num [Counted]⟩
  · exact ⟨37991, 3019, by norm_num [Counted]⟩
  · exact ⟨50231, 163, by norm_num [Counted]⟩
  · exact ⟨50051, 3, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩

private theorem rows_50071 (n : ℕ) (hl : 50071 ≤ n) (hu : n ≤ 50080) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨48593, 739, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨48821, 313, by norm_num [Counted]⟩
  · exact ⟨50387, 313, by norm_num [Counted]⟩
  · exact ⟨48413, 277, by norm_num [Counted]⟩
  · exact ⟨49463, 613, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨49787, 97, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨50123, 43, by norm_num [Counted]⟩

private theorem rows_50081 (n : ℕ) (hl : 50081 ≤ n) (hu : n ≤ 50090) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49463, 103, by norm_num [Counted]⟩
  · exact ⟨48593, 1489, by norm_num [Counted]⟩
  · exact ⟨47657, 1213, by norm_num [Counted]⟩
  · exact ⟨49037, 349, by norm_num [Counted]⟩
  · exact ⟨49433, 163, by norm_num [Counted]⟩
  · exact ⟨50123, 37, by norm_num [Counted]⟩
  · exact ⟨49433, 109, by norm_num [Counted]⟩
  · exact ⟨50051, 37, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩

private theorem rows_50091 (n : ℕ) (hl : 50091 ≤ n) (hu : n ≤ 50100) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49943, 37, by norm_num [Counted]⟩
  · exact ⟨50591, 499, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨50051, 43, by norm_num [Counted]⟩
  · exact ⟨49481, 307, by norm_num [Counted]⟩
  · exact ⟨49787, 103, by norm_num [Counted]⟩
  · exact ⟨48341, 439, by norm_num [Counted]⟩
  · exact ⟨50291, 193, by norm_num [Counted]⟩
  · exact ⟨49481, 103, by norm_num [Counted]⟩
  · exact ⟨49787, 313, by norm_num [Counted]⟩

private theorem rows_50101 (n : ℕ) (hl : 50101 ≤ n) (hu : n ≤ 50110) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49943, 79, by norm_num [Counted]⟩
  · exact ⟨49811, 97, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 19, by norm_num [Counted]⟩
  · exact ⟨44987, 853, by norm_num [Counted]⟩
  · exact ⟨49943, 163, by norm_num [Counted]⟩
  · exact ⟨49481, 313, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨48593, 379, by norm_num [Counted]⟩
  · exact ⟨50123, 13, by norm_num [Counted]⟩

private theorem rows_50111 (n : ℕ) (hl : 50111 ≤ n) (hu : n ≤ 50120) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨45677, 739, by norm_num [Counted]⟩
  · exact ⟨48623, 1489, by norm_num [Counted]⟩
  · exact ⟨49787, 163, by norm_num [Counted]⟩
  · exact ⟨49787, 109, by norm_num [Counted]⟩
  · exact ⟨49943, 43, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49463, 109, by norm_num [Counted]⟩
  · exact ⟨50051, 67, by norm_num [Counted]⟩
  · exact ⟨49121, 499, by norm_num [Counted]⟩
  · exact ⟨49811, 103, by norm_num [Counted]⟩

private theorem rows_50121 (n : ℕ) (hl : 50121 ≤ n) (hu : n ≤ 50130) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨22133, 6997, by norm_num [Counted]⟩
  · exact ⟨50231, 109, by norm_num [Counted]⟩
  · exact ⟨47741, 397, by norm_num [Counted]⟩
  · exact ⟨49811, 313, by norm_num [Counted]⟩
  · exact ⟨50051, 37, by norm_num [Counted]⟩
  · exact ⟨48197, 643, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨50231, 103, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩

private theorem rows_50131 (n : ℕ) (hl : 50131 ≤ n) (hu : n ≤ 50140) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49433, 349, by norm_num [Counted]⟩
  · exact ⟨50123, 3, by norm_num [Counted]⟩
  · exact ⟨49481, 163, by norm_num [Counted]⟩
  · exact ⟨50231, 97, by norm_num [Counted]⟩
  · exact ⟨49481, 109, by norm_num [Counted]⟩
  · exact ⟨50123, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49811, 109, by norm_num [Counted]⟩
  · exact ⟨49367, 193, by norm_num [Counted]⟩
  · exact ⟨50333, 193, by norm_num [Counted]⟩

private theorem rows_50141 (n : ℕ) (hl : 50141 ≤ n) (hu : n ≤ 50150) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨50123, 3, by norm_num [Counted]⟩
  · exact ⟨50123, 19, by norm_num [Counted]⟩
  · exact ⟨47717, 1213, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49037, 277, by norm_num [Counted]⟩
  · exact ⟨50543, 397, by norm_num [Counted]⟩
  · exact ⟨40853, 1549, by norm_num [Counted]⟩
  · exact ⟨50051, 97, by norm_num [Counted]⟩
  · exact ⟨50123, 13, by norm_num [Counted]⟩
  · exact ⟨49481, 223, by norm_num [Counted]⟩

theorem OMA.solution : OMA.R_oeis_a218867_R1.H1 := by
  intro n hu hl _
  by_cases h0 : n ≤ 50010
  · exact rows_50001 n (by omega) h0
  by_cases h1 : n ≤ 50020
  · exact rows_50011 n (by omega) h1
  by_cases h2 : n ≤ 50030
  · exact rows_50021 n (by omega) h2
  by_cases h3 : n ≤ 50040
  · exact rows_50031 n (by omega) h3
  by_cases h4 : n ≤ 50050
  · exact rows_50041 n (by omega) h4
  by_cases h5 : n ≤ 50060
  · exact rows_50051 n (by omega) h5
  by_cases h6 : n ≤ 50070
  · exact rows_50061 n (by omega) h6
  by_cases h7 : n ≤ 50080
  · exact rows_50071 n (by omega) h7
  by_cases h8 : n ≤ 50090
  · exact rows_50081 n (by omega) h8
  by_cases h9 : n ≤ 50100
  · exact rows_50091 n (by omega) h9
  by_cases h10 : n ≤ 50110
  · exact rows_50101 n (by omega) h10
  by_cases h11 : n ≤ 50120
  · exact rows_50111 n (by omega) h11
  by_cases h12 : n ≤ 50130
  · exact rows_50121 n (by omega) h12
  by_cases h13 : n ≤ 50140
  · exact rows_50131 n (by omega) h13
  exact rows_50141 n (by omega) hu
