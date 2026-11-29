import research.erdos1052.FiveOddFour19477RequiredPrimes

/-! A weighted profile once the suppliers of 397 and 8191 are known. -/

namespace Erdos1052.ForcedCore

def oddFourAfter16381Special : Finset ℕ := insert 397 (insert 8191 oddFourAfter19477Special)

def oddFourAfter16381Gate (missing p : ℕ) : Bool :=
  oddFourAfter19477Gate missing p && decide ((397∣p+1 → p=12703) ∧ (8191∣p+1 → p=16381))

def oddFourAfter16381Edge (missing r p : ℕ) : Bool :=
  oddFourAfter16381Gate missing p && decide p.Prime &&
  decide (∀ d∈Finset.range r, d.Prime → d≠2 → d≠5 → ¬d∣p+1)

def oddFourAfter16381Keep (missing cut p : ℕ) : Bool :=
  if p≤cut then oddFourAfter16381Gate missing p else true

theorem after16381_edge_of_gate_false {missing r p : ℕ} (h : oddFourAfter16381Gate missing p=false) :
    oddFourAfter16381Edge missing r p=false := by
  simp [oddFourAfter16381Edge,h]

theorem after16381_edge_of_composite {missing r p d : ℕ} (lo : 1<d) (hi : d<p) (div : d∣p) :
    oddFourAfter16381Edge missing r p=false := by
  have h : ¬p.Prime := by
    intro pr
    rcases (Nat.dvd_prime pr).mp div with one|all
    · exact Nat.lt_irrefl 1 (one ▸ lo)
    · exact Nat.lt_irrefl p (all ▸ hi)
  simp [oddFourAfter16381Edge,h]

theorem after16381_edge_of_smaller {missing r p d : ℕ}
    (lo : d<r) (prime : d.Prime) (d2 : d≠2) (d5 : d≠5) (div : d∣p+1) :
    oddFourAfter16381Edge missing r p=false := by
  have h : ¬(∀ c∈Finset.range r, c.Prime → c≠2 → c≠5 → ¬c∣p+1) :=
    fun claim => claim d (Finset.mem_range.mpr lo) prime d2 d5 div
  simp only [oddFourAfter16381Edge,decide_eq_false h,Bool.and_false]

set_option maxRecDepth 16000 in
theorem five_odd_four_after_16381_excludes {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourAfter16381Special (oddFourAfter16381Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourAfter19477Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap11677 : (934160/934158:ℚ)≤profileWeight rows 11677)
    (cap15991 : (319820/319818:ℚ)≤profileWeight rows 15991)
    (cap31981 : (255848/255846:ℚ)≤profileWeight rows 31981)
    (link31981 : abundance 31981*profileWeight rows 31981≤profileWeight rows 15991)
    (cap19477 : (389540/389538:ℚ)≤profileWeight rows 19477)
    (cap38953 : (8491754/8491752:ℚ)≤profileWeight rows 38953)
    (link38953 : abundance 38953*profileWeight rows 38953≤profileWeight rows 19477)
    (link12703 : abundance 12703*profileWeight rows 12703≤profileWeight rows 397)
    (link16381 : abundance 16381*profileWeight rows 16381≤profileWeight rows 8191)
    (gap : (1+1/(2:ℚ)^103)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourAfter16381Keep missing cut) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  have occupied := (five_odd_four_19477_required_primes prime balance ares no2mod3 minimum emin four e3
    core no313 p997 p5839 source127 source997).2
  have gate (p : ℕ) (hp : p∈P) (h : oddFourAfter19477Gate missing p=true) :
      oddFourAfter16381Gate missing p=true := by
    simp only [oddFourAfter16381Gate,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h,occupied p hp⟩
  apply five_odd_four_after_19477_excludes_with cutMin checked slotCap cap11677 cap15991 cap31981
    link31981 cap19477 cap38953 link38953 gap prime balance ares no2mod3 minimum emin four e3 core
    no313 p997 p5839 source127 source997 mp m2 m5 absent
  · intro p hp h
    unfold oddFourAfter16381Keep
    split
    · exact gate p hp h
    · rfl
  · intro p hp r _ _ min h
    simp only [oddFourAfter16381Edge,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨gate p hp h,(prime p hp).1⟩,?_⟩
    intro d hd dp d2 d5 dd
    exact (not_le_of_gt (Finset.mem_range.mp hd)) (min d dp d2 d5 (by simpa only [Nat.add_comm 1 p] using dd))
  · intro p hp r _ sr notBase div
    have dp : r∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    simp only [oddFourAfter16381Special,Finset.mem_insert] at sr
    rcases sr with rfl|rfl|base
    · rw [(occupied p hp).1 dp]
      exact link12703
    · rw [(occupied p hp).2 dp]
      exact link16381
    · exact (notBase base).elim

end Erdos1052.ForcedCore
