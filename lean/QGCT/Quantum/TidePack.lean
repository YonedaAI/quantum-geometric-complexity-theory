module

public import QGCT.Quantum.TideFamily

/-!
# Maximal disjoint collection of controlled cuts
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


open PairedCut

def NoPaired (D : Frame C A π) (k e : ℕ) (ρ : Fin n → Fin n)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :=
  ∀ a : D.PairedCut k e, a.mate ≠ ρ a.pivot → Disjoint a.labels X → Disjoint a.cover Y → False

lemma NoPaired.mono {ρ : Fin n → Fin n}
    (h : D.NoPaired k e ρ X Y) (hx : X ⊆ S) (hy : Y ⊆ U) :
    D.NoPaired k e ρ S U :=
  fun a hn h' h'' => h a hn (h'.mono_right hx) (h''.mono_right hy)

theorem pack_paired (D : Frame C A π) (k e : ℕ) (ρ : Fin n → Fin n) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :
    ∃ L : Finset (D.PairedCut k e), ∃ X' Y', Packed L ∧
      (∀ a ∈ L, a.mate ≠ ρ a.pivot) ∧ X ⊆ X' ∧ Y ⊆ Y' ∧
      D.NoPaired k e ρ X' Y' ∧ D.pressure X' Y' ≤ D.pressure X Y + (e+6)*L.card := by
  let W := D.active.powerset.filter fun S =>
    ∃ L : Finset (D.PairedCut k e), Packed L ∧
      (∀ a ∈ L, a.mate ≠ ρ a.pivot) ∧ pivots L = S
  have mem {L : Finset (D.PairedCut k e)} (h : Packed L) (hu : ∀ a ∈ L, a.mate ≠ ρ a.pivot) :
      pivots L ∈ W :=
    mem_filter.mpr ⟨mem_powerset.mpr (pivot_sub.trans raw_active),L,h,hu,rfl⟩
  have h₀ : Packed (∅ : Finset (D.PairedCut k e)) := by simp [Packed]
  obtain ⟨S,hS,hmax⟩ := exists_max_image W Finset.card ⟨_,mem h₀ (by simp)⟩
  obtain ⟨L,h,hu,rfl⟩ := (mem_filter.mp hS).2
  refine ⟨L,X ∪ rawSet L,Y ∪ footprint L,h,hu,subset_union_left,subset_union_left,?_,?_⟩
  · intro a hn ha hb
    have h₁ := (disjoint_union_right.mp ha).2
    have h' := h.grow h₁ (disjoint_union_right.mp hb).2
    have he := hmax _ (mem h' (by simpa using And.intro hn hu))
    rw [pivots,image_insert,card_insert_of_notMem
      (show a.pivot ∉ L.image pivot from Packed.news h₁)] at he
    exact Nat.not_succ_le_self _ he
  have := card_union_le X (rawSet L)
  have := card_union_le Y (footprint L)
  have := slot_card L
  unfold pressure
  omega

end QGCT.Quantum.Residual.Frame
