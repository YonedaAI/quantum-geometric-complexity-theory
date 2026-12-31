module

public import QGCT.Quantum.RidgeHue

/-!
# Cap the returns using each root's limited fanout
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r s t l : Fin C.size}

open scoped Classical

variable {d' j' : Bool}

variable {F : Finset (Fin C.size)}

namespace Bases

variable (a : D.Bases k P X Y U V q u s v b b)

include a

lemma homogeneous (hs : ∃ r, D.Arm k X Y U r s b)
    (hv : ∃ p w, D.Pair v (!b) p w) : Basin.homogeneous D V b := by
  intro t ht
  simp only [a.cover,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact a.left.color
  · exact a.right.color
  · obtain ⟨_,hr⟩ := hs
    obtain ⟨_,_,he⟩ := hr.pair
    exact ⟨_,_,he⟩
  exact hv

lemma not_merge (hg : g ∈ U) (he : v ∈ D.exits g) : False := by
  have h := a.filled _ a.hv
  have h₁ := a.two_inputs
  have : 0 < (D.contacts U v).card :=
    card_pos.mpr ⟨_,mem_filter.mpr ⟨hg,feeds he⟩⟩
  omega

lemma back (e : D.Pent k P X Y T b U V F) (he : v ∈ D.exits u) :
    ((F ∩ D.marks T) ∩ D.exits u).card ≤ 1 := by
  have h : insert v ((F ∩ D.marks T) ∩ D.exits u) ⊆ D.exits u :=
    insert_subset he inter_subset_right
  have hn : v ∉ (F ∩ D.marks T) ∩ D.exits u :=
    fun h => e.below_clear a.hv (e.fresh (mem_inter.mp (mem_inter.mp h).1).1)
  have := (card_le_card h).trans (a.right.extra he)
  rw [card_insert_of_notMem hn] at this
  omega

lemma before_cap (e : D.Pent k P X Y T b U V F)
    (hp : D.Pair v (!b) (.gate u) (.gate s)) (hs : D.Arm k X Y U q s b) :
    (F ∩ D.marks T).card ≤ 3 := by
  let R := F ∩ D.marks T
  have h₁ : (D.contacts U u).card ≤ 2 := by have := a.filled _ a.hu;omega
  have h₂ : (R \ D.exits u).card ≤ (D.contacts U u).card := by
    refine e.limited sdiff_subset ?_
    intro g hg i hi r hr ht
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    obtain ⟨t,ht',he⟩ := e.from_inside (mem_inter.mp hr).1
    have hstep : D.LastStep q s t b := by
      simp only [a.cover,mem_insert,mem_singleton] at ht'
      rcases ht' with rfl|rfl|rfl|rfl
      · exact Or.inl (by simp)
      · exact (hn he).elim
      · exact Or.inl (by simp)
      exact Or.inr ⟨_,hp.swap⟩
    obtain ⟨l,hl,hx⟩ := a.next hg
    have h : l ∈ D.exits g := by simp [hx]
    obtain ⟨_,_,h₃⟩ := hs.pair
    simp only [a.cover,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact (a.left.prevent a.toBasin h₃ hstep (e.targets hi) ht (Or.inl h) he).elim
    · exact mem_filter.mpr ⟨hg,feeds h⟩
    · exact (a.left.prevent a.toBasin h₃ hstep (e.targets hi) ht (Or.inr h) he).elim
    exact (a.not_merge hg h).elim
  have h₃ := card_sdiff_add_card_inter R (D.exits u)
  have h₄ := a.back e hp.left
  unfold R at h₂ h₃
  omega

end Bases

end QGCT.Quantum.Residual.Frame
