module

public import QGCT.Quantum.RidgeArms

/-!
# The remaining common terminal cases
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x : BitString n} {g h q u v : Fin C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r s t l : Fin C.size}

open scoped Classical

variable {d' j' : Bool}

variable {F : Finset (Fin C.size)}

namespace Bases

variable (a : D.Bases k P X Y U V q u s v b b)

include a

lemma after_cap (e : D.Pent k P X Y T b U V F)
    (hp : D.Pair v (!b) (.gate q) (.gate u)) (hs : D.Arm k X Y U v s b) :
    (F ∩ D.marks T).card ≤ 3 := by
  let R := F ∩ D.marks T
  have h₁ : (D.contacts U s).card ≤ 1 := by have := a.filled _ a.hs;have := a.one;omega
  have h₂ : ((R \ D.exits u) \ D.exits q).card ≤ (D.contacts U s).card := by
    refine e.limited (sdiff_subset.trans sdiff_subset) ?_
    intro g hg i hi r hr ht
    obtain ⟨hr,hq⟩ := mem_sdiff.mp hr
    obtain ⟨hr,hu⟩ := mem_sdiff.mp hr
    obtain ⟨t,ht',he⟩ := e.from_inside (mem_inter.mp hr).1
    have hstep (x : Fin C.size) : D.LastStep x v t b := by
      simp only [a.cover,mem_insert,mem_singleton] at ht'
      rcases ht' with rfl|rfl|rfl|rfl
      · exact (hq he).elim
      · exact (hu he).elim
      · obtain ⟨_,_,he⟩ := hs.pair
        exact Or.inr ⟨_,he⟩
      exact Or.inl (by simp)
    obtain ⟨l,hl,hx⟩ := a.next hg
    have h : l ∈ D.exits g := by simp [hx]
    simp only [a.cover,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact (a.left.prevent a.toBasin hp (hstep _) (e.targets hi) ht (Or.inl h) he).elim
    · exact (a.right.prevent a.toBasin hp.swap (hstep _) (e.targets hi) ht (Or.inl h) he).elim
    · exact mem_filter.mpr ⟨hg,feeds h⟩
    exact (a.not_merge hg h).elim
  have h₃ := card_sdiff_add_card_inter R (D.exits u)
  have h₄ := a.back e hp.right
  have h₅ := card_sdiff_add_card_inter (R \ D.exits u) (D.exits q)
  have h₆ : ((R \ D.exits u) ∩ D.exits q).card ≤ 1 :=
    (card_le_card (inter_subset_inter sdiff_subset le_rfl)).trans (a.swap.back e hp.left)
  change R.card ≤ 3
  change (R ∩ D.exits u).card ≤ 1 at h₄
  omega

lemma last_arm (e : D.Pent k P X Y T b U V F) (he : D.ExcludesPent k P X Y)
    (hs : D.Arm k X Y U v s d') : D.TerminalPair k X Y U V := by
  obtain ⟨j,hp⟩ := a.after_merge hs
  rw [a.after_color e.test_wide hp hs] at hp
  rw [e.arm_bit hs] at hs
  exact e.terminal he (a.homogeneous ⟨_,hs⟩ ⟨_,_,hp⟩) (a.after_cap e hp hs)

lemma last_merge (e : D.Pent k P X Y T b U V F) (he : D.ExcludesPent k P X Y)
    (hs : D.Arm k X Y U q s d') (hp : D.Pair v j' (.gate u) (.gate s)) :
    D.TerminalPair k X Y U V := by
  rw [a.before_color e.test_wide hp hs] at hp
  rw [e.arm_bit hs] at hs
  exact e.terminal he (a.homogeneous ⟨_,hs⟩ ⟨_,_,hp⟩) (a.before_cap e hp hs)

end Bases

end QGCT.Quantum.Residual.Frame
