module

public import QGCT.Quantum.RidgeTint

/-!
# The uniform assignment or a terminal pair
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r s t : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Fringe

variable (a : D.Fringe k P X Y T U V F)

include a

theorem pent (he : AtBase D V b) (hr : D.Regular k (8*P) X Y)
    (hk : 100 ≤ k) (hP : 1 ≤ P) (hn : ¬ D.TerminalPair k X Y U V) :
    D.Pent k P X Y T b U V F := by
  have hp := a.paint he
  have hc : 4 < (tint D U T b).card :=
    lt_of_not_ge fun h => hn (hp.terminal_pair h)
  have eq : tint D U T b = T :=
    eq_of_subset_of_card_le hp.chosen (by rw [a.size];omega)
  rw [eq] at hp
  exact ⟨hp,fun i hi => (mem_filter.mp (show i ∈ tint D U T b by rw [eq];exact hi)).2,hr,hk,hP⟩

end Fringe

lemma Pent.arm_bit (a : D.Pent k P X Y T b U V F) (h : D.Arm k X Y U q u c) : c = b := by
  obtain ⟨i,g,r,hg,hi,ht,⟨w,hp⟩,_⟩ := h
  have hj := double_of_twins hi ht
  have hi' : i ∈ T := a.labels ▸ origin hj hg ht.first
  obtain ⟨t,ht',p,he⟩ := a.represented_bit _ hi'
  have := a.unique_leaf i hj _ hg _ ht' ht.first he.left
  subst t
  exact hp.bit he

lemma Bases.tint_base (a : D.Bases k P X Y U V q u s v b b) :
    Fringe.AtBase D V b := by
  intro g hg h
  simp only [a.cover,mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact a.left.color
  · exact a.right.color
  · rw [a.one] at h
    contradiction
  rw [a.two_inputs] at h
  contradiction

/-- One first merge and three arms, including branching patterns. -/
structure Rooted (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool)
    (U V F : Finset (Fin C.size)) (q : Fin C.size) : Prop
    extends D.Pent k P X Y T b U V F where
  base : q ∈ V
  begins : D.Root k P X Y U q b
  arms : ∀ g ∈ V, g ≠ q → ∃ r ∈ V, D.Arm k X Y U r g b

lemma Fringe.rooted (a : D.Fringe k P X Y T U V F)
    (hr : D.Regular k (8*P) X Y)
    (hk : 100 ≤ k) (hP : 1 ≤ P) (hn : ¬ D.TerminalPair k X Y U V)
    (hq : q ∈ V) (hb : D.Root k P X Y U q b)
    (ha : ∀ g ∈ V, g ≠ q → ∃ r ∈ V, ∃ c, D.Arm k X Y U r g c) :
    D.Rooted k P X Y T b U V F q := by
  have he : AtBase D V b := by
    intro g hg hc
    by_cases e : g = q
    · subst g
      exact hb.color
    obtain ⟨r,hr,c,h⟩ := ha _ hg e
    have ht : r ∈ D.contacts V g := mem_filter.mpr ⟨hr,feeds h.after⟩
    rw [card_eq_zero.mp hc] at ht
    contradiction
  have hp := a.pent he hr hk hP hn
  refine ⟨hp,hq,hb,?_⟩
  intro g hg he
  obtain ⟨r,hr,c,h⟩ := ha _ hg he
  exact ⟨_,hr,hp.arm_bit h ▸ h⟩

end QGCT.Quantum.Residual.Frame
