module

public import QGCT.Quantum.SpireSlots
public import QGCT.Quantum.BranchShape

/-!
# Bounding the number of excluded labels in two packings
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {z : BitString n} {h : Fin C.size} {w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}
    {U V M : Finset (Fin C.size)} {X' : Finset (Fin n)} {r : Fin C.size}
    {B : Finset (Fin C.size)} {Y' : Finset (Fin C.size)} {τ : ℕ}

open scoped Classical

theorem Escapes.spire (a : D.Escapes k P X Y τ) (b : D.Strong k P X Y) :
    15*(D.selected k X Y).card ≤ 4*D.live.card + 11*(D.singles k X Y).card +
      6*(D.heavy k).card + 4*(D.rim k X Y τ).card + 4 := by
  have h₁ := a.leaves
  have h₂ := a.outer
  have h₃ := b.chamber τ
  have h₄ := a.double_count
  have h₅ : (D.doubles k X Y).card + (D.singles k X Y).card =
      (D.selected k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₆ : (D.exterior k X Y τ).card + (D.chamber k X Y τ).card =
      (D.rest k X Y).card := card_sdiff_add_card_eq_card (D.chamber_sub _ _ _ _)
  have h₇ : (D.trapped k X Y τ).card + (D.leaving k X Y τ).card =
      (D.frontline k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₈ : (D.rest k X Y).card + (D.frontline k X Y).card =
      D.live.card := card_sdiff_add_card_eq_card (D.front_sub _ _ _)
  omega

/-- The two independent sources of assignments, the strong structural
condition after exclusions, and pressure including all those exclusions. -/
structure Supply (D : Frame C A π) (k P : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size))
    (X' : Finset (Fin n)) (Y' : Finset (Fin C.size)) (d e : ℕ) : Prop where
  shared : ∃ S T U V z, D.Cluster k P S T U V z ∧ T.card = d
  groups : ∃ S T U V z f m, D.Packet k P S T U V z f m ∧ T.card = e
  strong : D.Strong k P X' Y'
  pressure : D.pressure X' Y' ≤
    D.pressure X Y + 6*d + (D.blocked k).card + (D.heavy k).card + 16*e

lemma supply_of_regular (a : D.exhausted P X Y) (h : D.Cluster k P S T U V z)
    (r : D.Regular k P (X ∪ (S ∪ T)) (Y ∪ (U ∪ V))) :
    ∃ X' Y' d e, D.Supply k P X Y X' Y' d e := by
  let B := X ∪ (S ∪ T)
  let C' := Y ∪ (U ∪ V)
  let N := B ∪ D.blocked k
  let M := C' ∪ D.heavy k
  have h₁ : D.exhausted P B C' := a.mono subset_union_left subset_union_left
  have h₂ : D.exhausted P N M := h₁.mono subset_union_left subset_union_left
  have h₃ : D.Regular k P N M := r.shrink h₁ subset_union_left subset_union_left
  obtain ⟨A',T',U',V',w,f,m,hp,hs⟩ := h₂.packets h₃ subset_union_right subset_union_right
  refine ⟨_,_,T.card,T'.card,⟨S,T,U,V,z,h,rfl⟩,⟨A',T',U',V',w,f,m,hp,rfl⟩,hs,?_⟩
  have he : D.pressure N M ≤ D.pressure B C' + (D.blocked k).card + (D.heavy k).card := by
    have := card_union_le B (D.blocked k)
    have := card_union_le C' (D.heavy k)
    unfold pressure N M
    omega
  have ht : D.pressure B C' ≤ D.pressure X Y + 6*T.card := h.pressure _ _
  exact (hp.pressure N M).trans (by omega)

def Supply.defect (D : Frame C A π) (k : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) (d e : ℕ) :=
  d + e + (D.blocked k).card + (D.readyLabels k X Y).card

end QGCT.Quantum.Residual.Frame
