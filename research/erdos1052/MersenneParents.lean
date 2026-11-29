import research.erdos1052.PureSeedCounts
import research.erdos1052.RecurrentShiftPrimes
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

/-!
# Parents of Mersenne primes in stabilized supports

@witeg4's finite trace theorem, published in @Progren's reduction, supplies
a parent for each Mersenne prime greater than three outside the core
divisor sum. We combine it with @DPS0340's uniqueness theorem and stable
membership. For a fixed Mersenne prime, the parent eventually stabilizes
or eventually exceeds every bound. With infinitely many Mersenne members
there are infinitely many non-Mersenne limiting parents or infinitely
many Mersenne members of the latter kind.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

theorem finite_mersenne_parent {a c m : ℕ} {S : Finset ℕ} (D : SeedSupportData c a S) (hc : Odd c)
    (mem : m ∈ terminalSet S) (big : 3 < m) (outside : ¬m ∣ sigma c) :
    ∃! v : ℕ, v ∈ S ∧ m ∣ 1+v := by
  obtain ⟨ms,k,eq⟩ := mem_terminalSet.mp mem
  have tr := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.mersenne_trace_factor
    (a := a) (σ := sigma c) ((D.primes m ms).1) big ((Nat.add_comm m 1).trans eq) ms
    (fun p hp => (D.primes p hp).1.odd_of_ne_two (D.not_two p hp)) (D.completion hc).balance
  obtain ⟨v,vs,_,dv,_⟩ := tr.resolve_left outside
  refine ⟨v,⟨vs,dv⟩,?_⟩
  rintro w ⟨ws,dw⟩
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.unique_shift_parent
    (by have := D.exponent; omega) hc D.primes D.balance ms ws vs dw dv

/-- Every bounded interval eventually contains no parent, although a unique
finite-completion parent still exists. -/
def MersenneParentsEscape (S : ℕ → Finset ℕ) (m : ℕ) : Prop :=
  ∀ B : ℕ, ∀ᶠ n in atTop, (∃! v : ℕ, v ∈ S n ∧ m ∣ 1+v) ∧
    ∀ v ∈ S n, m ∣ 1+v → B < v

theorem stabilized_mersenne_parent_alternatives {c m : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (D : ∀ n, SeedSupportData c (a n) (S n)) (hc : Odd c) (hs : SupportStabilizes S L)
    (hm : m ∈ mersenneSupport L) (big : 3 < m) (outside : ¬m ∣ sigma c) :
    (∃ v ∈ L, m ∣ 1+v ∧ ∀ᶠ n in atTop, ∀ w ∈ S n, m ∣ 1+w → w=v) ∨
      (m ∈ unusedShiftPrimes c L ∧ MersenneParentsEscape S m) := by
  have members : ∀ᶠ n in atTop, m ∈ terminalSet (S n) :=
    (hs m).mono fun _ h => mem_terminalSet.mpr ⟨h.mpr hm.1,hm.2⟩
  by_cases fixed : ∃ v ∈ L, m ∣ 1+v
  · obtain ⟨v,vl,div⟩ := fixed
    refine Or.inl ⟨v,vl,div,?_⟩
    filter_upwards [members,hs v] with n mn vn
    intro w wm dw
    have uniq := finite_mersenne_parent (D n) hc mn big outside
    exact uniq.unique ⟨wm,dw⟩ ⟨vn.mpr vl,div⟩
  · have none (v : ℕ) (vl : v ∈ L) : ¬m ∣ 1+v := fun dv => fixed ⟨v,vl,dv⟩
    refine Or.inr ⟨⟨hm.1,outside,none⟩,?_⟩
    intro B
    filter_upwards [members,stable_finite_membership hs (Finset.range (B+1))] with n mn agree
    refine ⟨finite_mersenne_parent (D n) hc mn big outside,?_⟩
    intro v vm div
    by_contra! le
    exact none v ((agree v (Finset.mem_range.mpr (by omega))).mp vm) div

theorem infinite_mersennes_stable_or_escaping_parents {c : ℕ} {a : ℕ → ℕ}
    {S : ℕ → Finset ℕ} {L : Set ℕ} (D : ∀ n, SeedSupportData c (a n) (S n))
    (hc : Odd c) (hs : SupportStabilizes S L) (many : (mersenneSupport L).Infinite) :
    {v ∈ L | ordCompl[2] (1+v)≠1 ∧ ∃ m ∈ mersenneSupport L, 3 < m ∧ m ∣ 1+v}.Infinite ∨
      {m ∈ mersenneSupport L | m ∈ unusedShiftPrimes c L ∧ MersenneParentsEscape S m}.Infinite := by
  classical
  let V := {v ∈ L | ordCompl[2] (1+v)≠1 ∧ ∃ m ∈ mersenneSupport L, 3 < m ∧ m ∣ 1+v}
  let E := {m ∈ mersenneSupport L | m ∈ unusedShiftPrimes c L ∧ MersenneParentsEscape S m}
  change V.Infinite ∨ E.Infinite
  by_contra! finite
  have cover : mersenneSupport L ⊆ ((Finset.range 4 : Finset ℕ) : Set ℕ) ∪
      ((sigma c).divisors : Set ℕ) ∪ (⋃ v ∈ V, ((1+v).divisors : Set ℕ)) ∪ E := by
    intro m hm
    by_cases big : 3 < m
    · by_cases divides : m ∣ sigma c
      · have pos : 0<sigma c := Finset.prod_pos fun p _ => by omega
        exact Or.inl (Or.inl (Or.inr (Nat.mem_divisors.mpr ⟨divides,pos.ne'⟩)))
      · rcases stabilized_mersenne_parent_alternatives D hc hs hm big divides with stable | esc
        · obtain ⟨v,vl,div,_⟩ := stable
          obtain ⟨n,mn⟩ := (hs m).exists
          have prime := ((D n).primes m (mn.mpr hm.1)).1
          have notPow : ordCompl[2] (1+v)≠1 := by
            intro one
            have eq := Nat.ordProj_mul_ordCompl_eq_self (1+v) 2
            rw [one,Nat.mul_one] at eq
            have d2 := prime.dvd_of_dvd_pow (eq ▸ div)
            have le := Nat.le_of_dvd (by decide : 0<2) d2
            omega
          have vm : v ∈ V := ⟨vl,notPow,m,hm,big,div⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr
            ⟨vm,Nat.mem_divisors.mpr ⟨div,by omega⟩⟩⟩))
        · exact Or.inr ⟨hm,esc⟩
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_range.mpr (by omega))))
  exact many (((((Finset.range 4).finite_toSet.union (sigma c).divisors.finite_toSet).union
    (finite.1.biUnion fun v _ => (1+v).divisors.finite_toSet)).union finite.2).subset cover)

end Erdos1052.ForcedCore
