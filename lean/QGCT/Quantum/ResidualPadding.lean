module

public import QGCT.Quantum.ResidualSupply

/-!
# Simultaneous side assignments
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open Equiv.Perm

variable {m k t : ℕ} {J : Type} {D X W B : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {U : Fin (m*m) → Finset (Fin m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

open QGCT.Quantum.Paired

private lemma fillRemaining {A : Device D X p ∅ S read} (W : Finset (Fin m)) :
    ∃ C : Device (W ∪ D) X p ∅ S read,
    ∀ a ∈ D, ∀ b ∈ D, a ≠ p → ∀ s x, C.graph s x a b ↔ A.graph s x a b := by
  induction W using Finset.induction_on with
  | empty =>
    rw [empty_union]
    exact ⟨A,by simp⟩
  | @insert q W _ ih =>
    rw [insert_union]
    by_cases hq : q ∈ W ∪ D
    · rw [insert_eq_of_mem hq]
      exact ih
    obtain ⟨C,h⟩ := ih
    refine ⟨C.pad hq,?_⟩
    intro a ha b hb hn s x
    have ha' : a ∈ W ∪ D := mem_union_right _ ha
    have hb' : b ∈ W ∪ D := mem_union_right _ hb
    simpa only [Device.pad,graft,ite_eq_right hn,
      ite_eq_right (ne_of_mem_of_not_mem ha' hq),and_iff_right hb'] using h a ha b hb hn s x

/-- Insert every point of W with compulsory predecessor and successor.
All arcs between W and the old data, and all arcs within W, can
then be assigned at once. Only the backup port is exempt. -/
theorem padding (A : Device D X p ∅ S read) (z : BitString (m*m))
    (hd : Disjoint D W) (hm : D.card+2*W.card ≤ m) :
    ∃ C : Device univ X p ∅ S read,
      (∀ a ∈ D, ∀ b ∈ D, a ≠ p → ∀ s x, C.graph s x a b ↔ A.graph s x a b) ∧
      (∀ a ∈ D ∪ W, ∀ b ∈ D ∪ W, a ≠ p → b ≠ p → (a ∈ W ∨ b ∈ W) →
        ∀ s x, C.graph s x a b ↔ z (edge a b) = true) := by
  induction W using Finset.induction_on generalizing D with
  | empty =>
    have h := fillRemaining (A:=A) univ
    rw [union_eq_left.mpr (subset_univ D)] at h
    obtain ⟨C,hC⟩ := h
    exact ⟨C,hC,by simp⟩
  | @insert q W hqW ih =>
    rw [card_insert_of_notMem hqW] at hm
    have hq : q ∉ D := fun he => disjoint_left.mp hd he (mem_insert_self _ _)
    obtain ⟨d,hd'⟩ := spare (D:=insert q (D ∪ W)) (by
      have := card_insert_le q (D ∪ W)
      have := card_union_le D W
      omega)
    simp only [mem_insert,mem_union,not_or] at hd'
    have hdq : d ∉ insert q D := fun h => (not_or.mpr ⟨hd'.1,hd'.2.1⟩) (mem_insert.mp h)
    let E := insert d (insert q D)
    have hE : Disjoint E W := by
      have h := hd.mono_right (subset_insert q W)
      simp [E,hd'.2.2,hqW,h]
    have hsize : E.card+2*W.card ≤ m := by
      unfold E
      rw [card_insert_of_notMem hdq,card_insert_of_notMem hq]
      omega
    obtain ⟨C,h₁,h₂⟩ := ih (side A hq hdq z) hE hsize
    have hs : D ⊆ E := (subset_insert _ _).trans (subset_insert _ _)
    have hi : D ∪ insert q W ⊆ E ∪ W := by
      intro i h
      simp only [E,mem_union,mem_insert] at h ⊢
      tauto
    refine ⟨C,?_,?_⟩
    · intro a ha b hb hn s x
      exact (h₁ a (hs ha) b (hs hb) hn s x).trans (side_keep _ _ _ _ ha hn hb s x)
    intro a ha b hb hn hp hab s x
    by_cases h : a ∈ W ∨ b ∈ W
    · exact h₂ _ (hi ha) _ (hi hb) hn hp h s x
    have hqa : a ∈ D ∨ a = q := by
      simp only [mem_union,mem_insert] at ha
      tauto
    have hqb : b ∈ D ∨ b = q := by
      simp only [mem_union,mem_insert] at hb
      tauto
    have hq' : q ∈ E := mem_insert_of_mem (mem_insert_self _ _)
    rw [h₁ _ (hqa.elim (fun h => hs h) (fun h => h.symm ▸ hq'))
      _ (hqb.elim (fun h => hs h) (fun h => h.symm ▸ hq')) hn]
    simp only [mem_insert] at hab
    rcases hqa with ha'|rfl <;> rcases hqb with hb'|rfl
    · have := ne_of_mem_of_not_mem ha' hq
      have := ne_of_mem_of_not_mem hb' hq
      tauto
    · exact (side_bit A hq hdq z ha' hn s x).1
    · exact (side_bit A hq hdq z hb' hp s x).2
    simp [side,addPoint,hn,Ne.symm hd'.1]

end QGCT.Quantum.Residual
