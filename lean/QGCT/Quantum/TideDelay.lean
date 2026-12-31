module

public import QGCT.Quantum.TideCompare

/-!
# Exterior changes begin at the exposed reader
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


namespace PairedCut

variable {J : Finset (D.PairedCut k e)} {a b : D.PairedCut k e}

theorem Packed.delay (p : Packed J) (px : π x) (py : π y)
    (hx : ∀ a ∈ J, Fixed x D.z a.pins) (hv : Varies x y (rawSet J))
    (hb : ∀ a ∈ J, x a.mate = !x a.pivot) (hc : ∀ a ∈ J, a.Correct x y)
    (hg : g ∈ D.live) (ho : g ∉ interiors J) (hn : sig C g x ≠ sig C g y) :
    ∃ a ∈ J, a.outer ≤ g ∧ sig C a.outer x ≠ sig C a.outer y := by
  let Q := (D.live \ interiors J).filter fun q => sig C q x ≠ sig C q y
  have hm : g ∈ Q := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,ho⟩,hn⟩
  let q := Q.min' ⟨g,hm⟩
  have hq : q ∈ Q := Q.min'_mem _
  obtain ⟨hl,hne⟩ := mem_filter.mp hq
  obtain ⟨hl,hnq⟩ := mem_sdiff.mp hl
  have before : Earlier J x y q := by
    intro v h hu hh
    by_contra hf
    exact (Q.min'_le v (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,hf⟩,hh⟩)).not_gt hu
  have different (i) (hi : x i ≠ y i) : ∃ a ∈ J, i ∈ a.labels :=
    mem_biUnion.mp (show i ∈ rawSet J from by_contra fun h => hi (hv _ h))
  have hp : D.Shielded x y q := by
    constructor
    · intro i hi
      obtain ⟨a,ha,hi'⟩ := different i hi
      exact screenPins_lock (hx _ ha) hi'
    intro v ht hu hh t he
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp (before _ ht hu hh)
    exact hx a ha _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨v,hi,he⟩)))
  have hvar : Varies x y D.active := fun i hi => hv _ (fun h => hi (raw_active h))
  obtain ⟨w,hw,hh⟩ := D.honest px py hvar hl hp hne
  have out (a) (ha : a ∈ J) : q ∉ a.inside :=
    fun h => hnq (mem_biUnion.mpr ⟨_,ha,h⟩)
  have stop (a) (ha : a ∈ J) (hu : q ∈ ({a.first,a.second} : Finset _)) : False :=
    hne (p.compare ha px py (hx a ha) hv before (hb a ha) (hc a ha) hu)
  cases w with
  | input i =>
    obtain ⟨a,ha,hi⟩ := different i hh
    have he := (a.reach hi (mem_filter.mpr ⟨hl,hw⟩) (out a ha)).resolve_right (stop a ha)
    exact ⟨a,ha,he ▸ Q.min'_le g hm,he ▸ hne⟩
  | gate v =>
    obtain ⟨ht,hu⟩ := D.prior _ _ hw
    obtain ⟨a,ha,hi⟩ := mem_biUnion.mp (before _ ht hu hh)
    exact (stop a ha ((mem_union.mp (a.closed _ hi (mem_filter.mpr ⟨hl,hw⟩))).resolve_left
      (out a ha))).elim

end PairedCut

end QGCT.Quantum.Residual.Frame
