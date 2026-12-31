module

public import QGCT.Quantum.ShieldExpansion

/-!
# Placing marked arcs with overlapping endpoints

The first two arcs can have common tails, common heads, or opposite
directions. The endpoints of the third arc avoid the first two. All
other cutting points and all other exposed successors are clean.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Shield

variable {m : ℕ} {X : Finset (Fin m)} {a v g d b e : Fin m}

def Entry (u : Label) : Prop := u = 0 ∨ u = 1 ∨ u = 3

structure Fresh (a v g d b e : Fin m) : Prop where
  ba : b ≠ a
  bv : b ≠ v
  bg : b ≠ g
  bd : b ≠ d
  ea : e ≠ a
  ev : e ≠ v
  eg : e ≠ g
  ed : e ≠ d
  be : b ≠ e

structure Sites (X : Finset (Fin m)) (a v g d b e : Fin m)
    (u : Label) (p : Label ↪ Fin m) : Prop where
  entry : Entry u
  data : p u = a
  other : p 0 = g
  test : p 5 = b
  same : u = 1 ↔ v = d
  clean : ∀ i, p i ∈ X → i = 0 ∨ i = u ∨ i = 5

theorem sites (ha : a ∈ X) (hg : g ∈ X) (hb : b ∈ X)
    (hij : (a,v) ≠ (g,d)) (hf : Fresh a v g d b e) (hm : X.card + 9 ≤ m) :
    ∃ u p, Sites X a v g d b e u p := by
  let u : Label := if a = g then 0 else if v = d then 1 else 3
  have hu : Entry u := by unfold Entry u; grind
  have hz : u = 0 ↔ a = g := by simp [u]; split <;> simp
  have h5 : u ≠ 5 := by unfold Entry at hu; grind
  have hs : u = 1 ↔ v = d := by
    by_cases h : a = g
    · have hn : v ≠ d := fun h' => hij (Prod.ext h h')
      simp [u,h,hn]
    simp [u,h]
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Label ≤ Fintype.card ↥(Xᶜ) by
      rw [Fintype.card_coe,card_compl,Fintype.card_fin,Fintype.card_fin]; omega)
  let f : Label → Fin m := fun i => if i = 0 then g else if i = 5 then b else
    if i = u then a else (r i).val
  have hr (i : Label) : (r i).val ≠ a ∧ (r i).val ≠ g ∧ (r i).val ≠ b :=
    ⟨(ne_of_mem_of_not_mem ha (mem_compl.mp (r i).property)).symm,
     (ne_of_mem_of_not_mem hg (mem_compl.mp (r i).property)).symm,
     (ne_of_mem_of_not_mem hb (mem_compl.mp (r i).property)).symm⟩
  have hinj : Function.Injective f := by
    intro i j h
    have hi := hr i
    have hj := hr j
    have h₁ := hf.ba
    have h₂ := hf.bg
    have h₃ : (r i).val = (r j).val → i = j := fun h => r.injective (Subtype.ext h)
    unfold f at h
    grind
  refine ⟨u,⟨f,hinj⟩,hu,?_,rfl,by change f 5 = b; simp [f],hs,?_⟩
  · change f u = a
    unfold f
    split
    · exact (hz.mp ‹_›).symm
    simp
  intro i hi
  change f i ∈ X at hi
  have hn := mem_compl.mp (r i).property
  unfold f at hi
  grind

variable {u : Label} {p : Label ↪ Fin m} {Q : Perm (Fin m)}

structure Placed (X : Finset (Fin m)) (a v g d b e : Fin m)
    (u : Label) (p : Label ↪ Fin m) (Q : Perm (Fin m)) : Prop extends Sites X a v g d b e u p where
  cycle : Layout p univ Q
  left : Q (p u) = v
  right : Q (p 1) = d
  address : Q (p 5) = e
  isolated : ∀ x ∈ X ∪ cuts p, x ∉ ({p u,p 1,p 5} : Finset (Fin m)) → Q x ∉ X ∪ cuts p

theorem place (ha : a ∈ X) (hv : v ∈ X) (hg : g ∈ X) (hd : d ∈ X)
    (hb : b ∈ X) (he : e ∈ X) (hav : a ≠ v) (hgd : g ≠ d) (hij : (a,v) ≠ (g,d))
    (hf : Fresh a v g d b e) (hm : 2*(X.card+9) ≤ m) :
    ∃ u p Q, Placed X a v g d b e u p Q := by
  obtain ⟨u,p,h⟩ := sites ha hg hb hij hf (by omega)
  have hu := h.entry
  have h₀ := h.other
  have hx := h.data
  have h₅ := h.test
  have h₁ := h.same
  unfold Entry at hu
  have ha' : p u ≠ v := hx ▸ hav
  have hb' : p 5 ≠ v := h₅ ▸ hf.bv
  have hd' : p 0 ≠ d := h₀ ▸ hgd
  have hb'' : p 5 ≠ d := h₅ ▸ hf.bd
  obtain ⟨A,hA,hq⟩ := base p
  have hX (h' : v ∈ cuts p) : A (p u) = v := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h'
    have hi := h.clean i hv
    have hr : route 3 = 0 := rfl
    rw [hq]
    grind
  obtain ⟨B,hB,hl,hl'⟩ := hA.prescribe (mem_cuts _ u) hX
  have hY (h' : d ∈ insert v (cuts p)) : B (p 1) = d := by
    by_cases hsame : u = 1
    · rw [← hsame,hl,h₁.mp hsame]
    have hne : d ≠ v := fun he => hsame (h₁.mpr he.symm)
    rw [hl' _ (mem_cuts p 1) (p.injective.ne (Ne.symm hsame)),hq]
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_insert.mp h').resolve_left hne)
    have hi := h.clean i hd
    have hr : route 1 = 3 := rfl
    grind
  obtain ⟨C,hC,hr,hr'⟩ := hB.prescribe (mem_insert_of_mem (mem_cuts _ 1)) hY
  have hcl : C (p u) = v := by
    by_cases hsame : u = 1
    · exact (congrArg (C ∘ p) hsame).trans (hr.trans (h₁.mp hsame).symm)
    rw [hr' _ (mem_insert_of_mem (mem_cuts p u)) (p.injective.ne hsame),hl]
  have hne : e ∉ insert d (insert v (cuts p)) := by
    simp only [mem_insert,not_or]
    refine ⟨hf.ed,hf.ev,?_⟩
    intro h'
    obtain ⟨i,_,hi⟩ := mem_image.mp h'
    have hci := h.clean i (hi.symm ▸ he)
    have := hf.ea
    have := hf.eg
    have := hf.be
    grind
  obtain ⟨D,hD,ht,ht'⟩ := hC.prescribe (q:=e) (mem_insert_of_mem (mem_insert_of_mem
    (mem_cuts _ 5))) (fun h => (hne h).elim)
  let J : Finset (Fin m) := {p u,p 1,p 5}
  have hsub : insert e (insert d (insert v (cuts p))) ⊆ X ∪ cuts p :=
    insert_subset (mem_union_left _ he) (insert_subset (mem_union_left _ hd)
      (insert_subset (mem_union_left _ hv) subset_union_right))
  have hh : 2*(X ∪ cuts p).card ≤ m := (Nat.mul_le_mul_left _
    ((card_union_le _ _).trans_eq (by rw [cuts_card]))).trans hm
  have hJ : J ⊆ insert e (insert d (insert v (cuts p))) := by
    intro x hx'
    simp only [J,mem_insert,mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl <;> simp
  have h8 : p 8 ∉ J := by simp [J]; grind
  obtain ⟨Q,hQ,hfix,hout⟩ := hD.complete hsub hh J hJ h8
  refine ⟨u,p,Q,h,hQ,?_,?_,?_,hout⟩
  · rw [hfix _ (by simp [J]),ht' _ (by simp) (p.injective.ne (by grind)),hcl]
  · rw [hfix _ (by simp [J]),ht' _ (by simp) (p.injective.ne (by decide)),hr]
  rw [hfix _ (by simp [J]),ht]

end QGCT.Quantum.Shield
