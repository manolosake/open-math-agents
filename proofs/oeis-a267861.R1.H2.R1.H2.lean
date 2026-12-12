import OMAReductions.R_oeis_a267861_R1_H2_R1

/-- The first two slots are interchangeable. If they are both empty,
split the first occupied weight among earlier empty slots of the same
total weight, using the same fourth power in each of those slots. -/
theorem OMA.solution : OMA.R_oeis_a267861_R1_H2_R1.H2 := by
  intro n hn h
  obtain ⟨u,v,w,x,y,z,rfl⟩ := h
  by_cases hu : u = 0
  · subst u
    by_cases hv : v = 0
    · subst v
      by_cases hw : w = 0
      · subst w
        by_cases hx : x = 0
        · subst x
          by_cases hy : y = 0
          · subst y
            have hz : 0 < z := by
              by_contra! he
              simp [Nat.eq_zero_of_le_zero he] at hn
            exact ⟨0,z,z,z,0,0,Nat.zero_le _,hz,by ring⟩
          · exact ⟨0,y,0,y,0,z,Nat.zero_le _,Nat.pos_of_ne_zero hy,by ring⟩
        · exact ⟨0,x,x,0,y,z,Nat.zero_le _,Nat.pos_of_ne_zero hx,by ring⟩
      · exact ⟨w,w,0,x,y,z,le_rfl,Nat.pos_of_ne_zero hw,by ring⟩
    · exact ⟨0,v,w,x,y,z,Nat.zero_le _,Nat.pos_of_ne_zero hv,rfl⟩
  · rcases le_total u v with huv|hvu
    · exact ⟨u,v,w,x,y,z,huv,lt_of_lt_of_le (Nat.pos_of_ne_zero hu) huv,rfl⟩
    · exact ⟨v,u,w,x,y,z,hvu,Nat.pos_of_ne_zero hu,by ring⟩
