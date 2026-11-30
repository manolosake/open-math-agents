import BandwidthRowMatrix

open Finset BandwidthRowSet

namespace BandwidthCircularStep

def zeroSlot {w : ℕ} (hw : 0<w) : Fin (2*w) := ⟨0,by omega⟩
def label {L : ℕ} (i : Fin L) := if i.val=0 then L else i.val

def roll {w : ℕ} (u : Mask w) : Mask w :=
  univ.filter (fun i => ∃ j∈u,j.val+1=label i)

def nextMask {w : ℕ} (s : Mask w) (k : Fin (2*w+1)) : Mask w :=
  univ.filter (fun i => if i.val=0 then k.val=2*w else i.val=k.val ∨ i∈s)

lemma before {L : ℕ} (i : Fin L) : ∃ j : Fin L,j.val+1=label i := by
  have hi := i.isLt
  have h : 0<label i ∧ label i≤L := by unfold label; split <;> omega
  exact ⟨⟨label i-1,by omega⟩,by change label i-1+1=label i; omega⟩

lemma after {L : ℕ} (j : Fin L) : ∃ i : Fin L,label i=j.val+1 := by
  have hj := j.isLt
  by_cases h : j.val+1=L
  · exact ⟨⟨0,by omega⟩,by simpa [label] using h.symm⟩
  · exact ⟨⟨j.val+1,by omega⟩,by simp [label]⟩

lemma at_next {w : ℕ} (u : Mask w) (j i : Fin (2*w)) (h : label i=j.val+1) :
    i∈roll u ↔ j∈u := by
  simp only [roll,mem_filter,mem_univ,true_and,h]
  constructor
  · rintro ⟨x,hx,eq⟩
    have same : x=j := Fin.ext (by omega)
    simpa only [same] using hx
  · exact fun hj => ⟨j,hj,rfl⟩

lemma next_test {w : ℕ} (s : Mask w) (k : Fin (2*w+1)) (i : Fin (2*w)) :
    i∈nextMask s k ↔ label i=k.val ∨ ∃ x∈s,x.val=label i := by
  simp only [nextMask,mem_filter,mem_univ,true_and,label]
  by_cases z : i.val=0
  · simp only [z]
    have no : ¬ ∃ x∈s,x.val=2*w := by rintro ⟨x,_,eq⟩; have := x.isLt; omega
    simp [no,eq_comm]
  · simp only [if_neg z,Fin.val_inj,exists_eq_right]

lemma update {w : ℕ} (s u : Mask w) (k : Fin (2*w+1)) :
    (∀ j,j∈u ↔ j.val+1=k.val ∨ ∃ i∈s,i.val=j.val+1) ↔ roll u=nextMask s k := by
  constructor
  · intro h
    ext i
    obtain ⟨j,hj⟩ := before i
    rw [at_next u j i hj.symm,next_test,←hj,h]
  · intro h j
    obtain ⟨i,hi⟩ := after j
    rw [←at_next u j i hi,h,next_test,hi]

def stay {w : ℕ} (hw : 0<w) (s : Mask w) : Fin (2*w+1) :=
  if zeroSlot hw∈s then Fin.last (2*w) else 0

lemma stay_legal {w : ℕ} (hw : 0<w) (s u : Mask w) :
    legal w s u (stay hw s) ↔ roll u=s := by
  unfold legal
  rw [update]
  by_cases h0 : zeroSlot hw∈s
  · have pos : (0:ℕ)<2*w := by omega
    have mask : nextMask s (Fin.last (2*w))=s := by
      ext i
      by_cases z : i.val=0
      · have he : i=zeroSlot hw := Fin.ext z
        simpa [nextMask,he,zeroSlot] using h0
      · have ne : i.val≠2*w := Nat.ne_of_lt i.isLt
        simp [nextMask,z,ne]
    have free : ∀ i∈s,i.val≠2*w := fun i _ => Nat.ne_of_lt i.isLt
    simp only [stay,if_pos h0,Fin.val_last,mask]
    refine ⟨fun h => h.2.2.2,fun e => ⟨by omega,free,Or.inr ⟨zeroSlot hw,h0,rfl⟩,e⟩⟩
  · have free : ∀ i∈s,i.val≠0 := by
      intro i hi eq; exact h0 ((show i=zeroSlot hw from Fin.ext eq) ▸ hi)
    have mask : nextMask s 0=s := by
      ext i
      by_cases z : i.val=0
      · have he : i=zeroSlot hw := Fin.ext z
        have nonzero : 0≠2*w := by omega
        simpa [nextMask,he,zeroSlot,nonzero] using h0
      · simp [nextMask,z]
    simp only [stay,if_neg h0,Fin.val_zero,mask]
    refine ⟨fun h => h.2.2.2,fun e => ⟨by omega,free,Or.inl True.intro,e⟩⟩

def chooseSlot {w : ℕ} (i : Fin (2*w)) : Fin (2*w+1) := i.castSucc

lemma replace_legal {w : ℕ} (hw : 0<w) (s u : Mask w) (i : Fin (2*w))
    (hi : i.val≠0) : legal w s u (chooseSlot i) ↔
      zeroSlot hw∈s ∧ i∉s ∧ i.val≠w ∧ roll u=insert i (s.erase (zeroSlot hw)) := by
  have fm : (∀ x∈s,x.val≠i.val) ↔ i∉s := by
    constructor
    · exact fun f h => f i h rfl
    · intro h x hx e; exact h ((Fin.ext e : x=i) ▸ hx)
  have zm : (∃ x∈s,x.val=0) ↔ zeroSlot hw∈s := by
    constructor
    · rintro ⟨x,hx,e⟩; exact (show x=zeroSlot hw from Fin.ext e) ▸ hx
    · exact fun h => ⟨zeroSlot hw,h,rfl⟩
  have mask : nextMask s (chooseSlot i)=insert i (s.erase (zeroSlot hw)) := by
    ext j
    by_cases z : j.val=0
    · have eq : j=zeroSlot hw := Fin.ext z
      have outside : i.val≠2*w := Nat.ne_of_lt i.isLt
      simp [nextMask,chooseSlot,eq,zeroSlot,Ne.symm hi,outside,Fin.ext_iff]
    · have nz : j≠zeroSlot hw := fun e => z (congrArg Fin.val e)
      simp [nextMask,chooseSlot,z,nz,Fin.val_inj]
  unfold legal
  rw [update,mask]
  change (i.val≠w ∧ (∀ x∈s,x.val≠i.val) ∧ (i.val=0 ∨ ∃ x∈s,x.val=0) ∧ _) ↔ _
  rw [fm,zm]
  tauto

/-- On a circularly indexed frontier every step either leaves the mask fixed or moves its
outgoing occupied bit to an empty slot other than the diametrically opposite slot. -/
theorem classify {w : ℕ} (hw : 0<w) (s u : Mask w) (k : Fin (2*w+1)) :
    legal w s u k ↔
      (k=stay hw s ∧ roll u=s) ∨
      ∃ i : Fin (2*w), k=chooseSlot i ∧ i.val≠0 ∧ zeroSlot hw∈s ∧ i∉s ∧ i.val≠w ∧
        roll u=insert i (s.erase (zeroSlot hw)) := by
  constructor
  · intro h
    by_cases kz : k.val=0
    · have un : zeroSlot hw∉s := fun hz => h.2.1 _ hz kz.symm
      have eq : k=stay hw s := by apply Fin.ext; simpa [stay,un] using kz
      exact Or.inl ⟨eq,(stay_legal hw s u).mp (eq ▸ h)⟩
    · by_cases kl : k.val=2*w
      · obtain ⟨a,ha,e⟩ := h.2.2.1.resolve_left kz
        have present : zeroSlot hw∈s := (show a=zeroSlot hw from Fin.ext e) ▸ ha
        have same : k=stay hw s := by apply Fin.ext; simpa [stay,present] using kl
        exact Or.inl ⟨same,(stay_legal hw s u).mp (same ▸ h)⟩
      · let i : Fin (2*w) := ⟨k.val,by have := k.isLt; omega⟩
        have same : k=chooseSlot i := Fin.ext rfl
        exact Or.inr ⟨i,same,kz,(replace_legal hw s u i kz).mp (same ▸ h)⟩
  · rintro (⟨rfl,h⟩|⟨i,rfl,hi,h⟩)
    · exact (stay_legal hw s u).mpr h
    · exact (replace_legal hw s u i hi).mpr h

lemma label_injective {L : ℕ} : Function.Injective (@label L) := by
  intro i j h
  apply Fin.ext
  have ih := i.isLt
  have jh := j.isLt
  unfold label at h
  split at h <;> split at h <;> omega

def unroll {w : ℕ} (s : Mask w) : Mask w :=
  univ.filter (fun j => ∃ i∈s,label i=j.val+1)

lemma unroll_at {w : ℕ} (s : Mask w) (j i : Fin (2*w)) (h : label i=j.val+1) :
    j∈unroll s ↔ i∈s := by
  simp only [unroll,mem_filter,mem_univ,true_and,←h]
  constructor
  · rintro ⟨b,hb,e⟩
    exact (label_injective e) ▸ hb
  · exact fun hi => ⟨i,hi,rfl⟩

def rotation (w : ℕ) : Mask w ≃ Mask w where
  toFun := roll
  invFun := unroll
  left_inv s := by
    ext j
    obtain ⟨i,h⟩ := after j
    rw [unroll_at _ j i h,at_next _ j i h]
  right_inv s := by
    ext i
    obtain ⟨j,h⟩ := before i
    rw [at_next _ j i h.symm,unroll_at _ j i h.symm]

def eligible {w : ℕ} (hw : 0<w) (s : Mask w) (i : Fin (2*w)) : Prop :=
  i.val≠0 ∧ zeroSlot hw∈s ∧ i∉s ∧ i.val≠w

def move {w : ℕ} (hw : 0<w) (s : Mask w) (i : Fin (2*w)) : Mask w :=
  insert i (s.erase (zeroSlot hw))

def transition {w : ℕ} (hw : 0<w) (s t : Mask w) : Prop :=
  t=s ∨ ∃ i,eligible hw s i ∧ t=move hw s i

lemma move_ne {w : ℕ} {hw : 0<w} {s : Mask w} {i : Fin (2*w)}
    (hi : eligible hw s i) : move hw s i≠s := by
  intro e
  exact hi.2.2.1 (e ▸ (mem_insert_self i (s.erase (zeroSlot hw))))

lemma move_unique {w : ℕ} {hw : 0<w} {s : Mask w} {i j : Fin (2*w)}
    (hi : eligible hw s i) (e : move hw s i=move hw s j) : i=j := by
  have mem : i∈move hw s j := e ▸ (mem_insert_self i (s.erase (zeroSlot hw)))
  rcases mem_insert.mp mem with same | old
  · exact same
  · exact (hi.2.2.1 (mem_of_mem_erase old)).elim

lemma choices_unique {w : ℕ} (hw : 0<w) (s u : Mask w) :
    Subsingleton (Edge w s u) := by
  constructor
  rintro ⟨k,hk⟩ ⟨l,hl⟩
  apply Subtype.ext
  rcases (classify hw s u k).mp hk with ⟨ek,sk⟩ | ⟨i,ek,iz,ip,im,io,em⟩
  · rcases (classify hw s u l).mp hl with ⟨el,_⟩ | ⟨j,_,jz,jp,jm,jo,ej⟩
    · exact ek.trans el.symm
    · exact (move_ne (hw:=hw) (i:=j) ⟨jz,jp,jm,jo⟩ (ej.symm.trans sk)).elim
  · rcases (classify hw s u l).mp hl with ⟨_,sl⟩ | ⟨j,el,_,_,_,_,ej⟩
    · exact (move_ne (hw:=hw) (i:=i) ⟨iz,ip,im,io⟩ (em.symm.trans sl)).elim
    · have ij := move_unique (hw:=hw) (s:=s) (i:=i) (j:=j) ⟨iz,ip,im,io⟩ (em.symm.trans ej)
      exact ek.trans ((congrArg chooseSlot ij).trans el.symm)

lemma edge_iff {w : ℕ} (hw : 0<w) (s u : Mask w) :
    Nonempty (Edge w s u) ↔ transition hw s (roll u) := by
  constructor
  · rintro ⟨⟨k,h⟩⟩
    rcases (classify hw s u k).mp h with ⟨_,hs⟩ | ⟨i,_,iz,ip,im,io,em⟩
    · exact Or.inl hs
    · exact Or.inr ⟨i,⟨iz,ip,im,io⟩,em⟩
  · rintro (hs|⟨i,hi,e⟩)
    · exact ⟨⟨_,(stay_legal hw s u).mpr hs⟩⟩
    · exact ⟨⟨_,(replace_legal hw s u i hi.1).mpr ⟨hi.2.1,hi.2.2.1,hi.2.2.2,e⟩⟩⟩

open Classical in
noncomputable def sparse {w : ℕ} (hw : 0<w) : Matrix (Mask w) (Mask w) ℕ :=
  fun s u => if transition hw s (roll u) then 1 else 0

theorem sparse_eq {w : ℕ} (hw : 0<w) : matrix w=sparse hw := by
  classical
  ext s u
  by_cases h : transition hw s (roll u)
  · simpa only [matrix,sparse,if_pos h] using
      (Nat.card_eq_one_iff_unique.mpr ⟨choices_unique hw s u,(edge_iff hw s u).mpr h⟩)
  · let : IsEmpty (Edge w s u) := ⟨fun e => h ((edge_iff hw s u).mp ⟨e⟩)⟩
    simp [matrix,sparse,h]

theorem catalogue_sparse (n : ℕ) :
    OMA.S_oeis_a259783.sequence n=(sparse (w:=10) (by decide)^n) (boundary 10) (boundary 10) := by
  rw [←sparse_eq,catalogue_entry]

end BandwidthCircularStep
