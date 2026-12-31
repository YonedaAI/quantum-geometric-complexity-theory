module

public import QGCT.Quantum.ContourRestrict

/-!
# A controlled boundary with an additional arbitrary set of exits
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical

/-- The region U is a monotone binary circuit. Its direct boundary B
has one raw coordinate per gate, with arbitrary reuse of the interior.
The further exits H may have any form. -/
structure ControlledCut (D : Frame C A π) (i : Fin n) (U B H : Finset (Fin C.size)) where
  label : Fin C.size → Fin n
  parent : Fin C.size → Fin C.size
  bit : Fin C.size → Bool
  active : i ∈ D.active
  controls : ∀ g ∈ B, label g ∈ D.active
  raw : D.readers (.input i) ⊆ U ∪ H
  different : ∀ g ∈ B, label g ≠ i
  mono : ∀ g ∈ U, ∃ b p w, D.Pair g b p w
  enclosed : ∀ g ∈ U, D.exits g ⊆ U ∪ B ∪ H
  direct : ∀ g ∈ B, g ∉ U
  inside : ∀ g ∈ B, parent g ∈ U
  read : ∀ g ∈ B, D.Pair g (bit g) (.input (label g)) (.gate (parent g))
  limit : ∀ g ∈ B, ∀ h ∈ B, g ≠ h → label g = label h →
    ∀ r ∈ D.readers (.input (label g)), r = g ∨ r = h
  clean : Disjoint (U ∪ B) H
  output : D.out ∉ U

namespace ControlledCut

variable (a : D.ControlledCut i U B H)

def labels := insert i (B.image a.label)
def pins (a : D.ControlledCut i U B H) := D.screenPins a.labels U (U ∪ B)

lemma sub : a.labels ⊆ D.active := insert_subset a.active (image_subset_iff.mpr a.controls)

lemma free : Disjoint a.pins D.active := D.screenPins_free _ _ _

/-- After conditioning the exceptional exits, the ordinary monotone
collision theorem applies. No ordering of the direct exits is assumed. -/
def fence (x : BitString n) : (D.restrictAt x H a.free).Fence i U B where
  label := a.label
  parent := a.parent
  bit := a.bit
  reverse := false
  active := a.active
  controls := a.controls
  raw := by
    intro g hg
    obtain ⟨hr,hn⟩ := mem_sdiff.mp (restrictAt_reads _ hg)
    exact (mem_union.mp (a.raw hr)).resolve_right hn
  not_target := fun h => a.different _ h
  mono := by
    intro g hg
    obtain ⟨b,p,w,h⟩ := a.mono _ hg
    exact Or.inl ⟨_,_,_,restrictAt_pair _ (disjoint_left.mp a.clean (mem_union_left _ hg))
      h,fun _ => rfl⟩
  exit := by
    intro g hg h hh
    obtain ⟨hr,hn⟩ := mem_sdiff.mp (restrictAt_reads _ hh)
    exact (mem_union.mp (a.enclosed _ hg hr)).resolve_right hn
  outside := a.direct
  inside := a.inside
  pair := fun _ h => restrictAt_pair _ (disjoint_left.mp a.clean (mem_union_right _ h)) (a.read _ h)
  limit := fun _ hg _ hh ne e _ he => a.limit _ hg _ hh ne e _ (mem_sdiff.mp (restrictAt_reads _ he)).1

lemma covered (x : BitString n) : (a.fence x).pins ⊆ a.pins := by
  refine union_subset (union_subset (biUnion_subset.mpr ?_) (biUnion_subset.mpr ?_))
    (biUnion_subset.mpr ?_)
  · intro j hj
    exact restrictAt_shield _ (fun _ h =>
      mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨j,hj,h⟩)))
  · intro g hg
    exact restrictAt_shield _ (fun _ h =>
      mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨g,hg,h⟩)))
  intro g hg
  exact union_subset le_rfl (fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨g,hg,h⟩))

end ControlledCut

end QGCT.Quantum.Residual.Frame
