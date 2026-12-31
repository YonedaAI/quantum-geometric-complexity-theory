module

public import QGCT.Quantum.ContourFamily
public import QGCT.Quantum.ResidualStage

/-!
# Exhausting disjoint projection trials
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


open Trial

def NoTrial (D : Frame C A π) (k K e : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :=
  ∀ a : D.Trial k K e, Disjoint a.labels X → Disjoint a.gains Y → False

lemma NoTrial.mono (h : D.NoTrial k K e X Y) (hx : X ⊆ S) (hy : Y ⊆ U) :
    D.NoTrial k K e S U :=
  fun a h' h'' => h a (h'.mono_right hx) (h''.mono_right hy)

theorem pack_trials (D : Frame C A π) (k K e : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :
    ∃ L : Finset (D.Trial k K e), ∃ X' Y', Packed L ∧ X ⊆ X' ∧ Y ⊆ Y' ∧
      D.NoTrial k K e X' Y' ∧ D.pressure X' Y' ≤ D.pressure X Y + e*L.card := by
  let W := D.active.powerset.filter fun S =>
    ∃ L : Finset (D.Trial k K e), Packed L ∧ keys L = S
  have mem {L : Finset (D.Trial k K e)} (h : Packed L) : keys L ∈ W :=
    mem_filter.mpr ⟨mem_powerset.mpr (keys_sub _),L,h,rfl⟩
  have h₀ : Packed (∅ : Finset (D.Trial k K e)) := by simp [Packed]
  obtain ⟨S,hS,hmax⟩ := exists_max_image W Finset.card ⟨_,mem h₀⟩
  obtain ⟨L,h,rfl⟩ := (mem_filter.mp hS).2
  refine ⟨L,X ∪ footprint L,Y ∪ savings L,h,subset_union_left,subset_union_left,?_,?_⟩
  · intro a ha hb
    have h₁ := (disjoint_union_right.mp ha).2
    have h' := h.grow h₁ (disjoint_union_right.mp hb).2
    have he := hmax _ (mem h')
    rw [keys,image_insert,card_insert_of_notMem (show a.pivot ∉ L.image pivot from Packed.news h₁)] at he
    exact Nat.not_succ_le_self _ he
  have := card_union_le X (footprint L)
  have := card_union_le Y (savings L)
  have := slot_card L
  unfold pressure
  omega

end QGCT.Quantum.Residual.Frame
