module

public import QGCT.Quantum.ContourDetect

/-!
# Paying the same trial for assigned and recovered labels
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k P e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R E N : Finset (Fin n)}

open scoped Classical


variable {α : BitString n → Prop}

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F) (r : D.Readers k X Y)
include a

lemma restore_all (hn : N = D.exteriorPairs k X Y T V)
    (hT : T ⊆ E) (hE : F.image r.tag ⊆ E)
    (hu : (U ∪ V) ∪ F ⊆ H) (hh : D.marks N ⊆ H)
    (hz : ∀ t ∈ r.later F, z (r.tag t) = r.bit t)
    (hl : ∀ i ∈ N, D.marker i ≤ D.marker j)
    (hx : ∀ x, α x →
      D.LabTest j E ((r.later F).image r.tag) (D.screenPins E (U ∪ V) H) z x) :
    (∀ q ∈ D.marks N, D.SavesAt α q) ∧
      ∀ q ∈ U ∩ D.marks N, Settled C α (.gate q) := by
  have hp : D.Present α H := fun x h => LabTest.present D j E
    ((r.later F).image r.tag) (U ∪ V) H z x (hx x h)
  have both {i} (hi : i ∈ N) {g h v b} (p : D.OutsidePair i U V F g h v b) :
      Settled C α (.gate g) ∧ D.SavesAt α h := by
    have h₁ := hh (mem_biUnion.mpr ⟨i,hi,p.left.left⟩)
    have h₂ := hh (mem_biUnion.mpr ⟨i,hi,p.right.left⟩)
    have h₃ (x) (h : α x) : traceAt C x (.gate v) = b :=
      a.restore r (hn ▸ hi) p hT hE hu h₂ hz (hl _ hi) (hx x h)
    exact ⟨p.left.swap.forced_at hp h₁ h₃,p.right.swap.simplify hp h₂ ⟨b,h₃⟩⟩
  constructor
  · intro q hq
    obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hq
    obtain ⟨g,h,v,b,p⟩ := a.external_pair (i:=i) (hn ▸ hi)
    rw [p.readers] at hr
    rcases mem_insert.mp hr with rfl|he
    · exact (both hi p).1.saves D
    rw [mem_singleton.mp he]
    exact (both hi p).2
  intro q hq
  obtain ⟨hq,hm⟩ := mem_inter.mp hq
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hm
  obtain ⟨g,h,v,b,p⟩ := a.external_pair (i:=i) (hn ▸ hi)
  have eq := a.unique_leaf _ (a.targets (exterior_sub (hn ▸ hi))) _ hq _ p.leaf hr p.left.left
  rw [eq]
  exact (both hi p).1

lemma joint (hn : N = D.exteriorPairs k X Y T V) (hS : S = (r.later F).image r.tag)
    (hW : B = U ∩ D.marks N ∪ r.later F)
    (hT : T ⊆ E) (hE : F.image r.tag ⊆ E)
    (hu : (U ∪ V) ∪ F ⊆ H)
    (hh : D.marks (N ∪ S) ∪ B.biUnion D.exits ⊆ H)
    (hz : ∀ t ∈ r.later F, z (r.tag t) = r.bit t)
    (hl : ∀ i ∈ N, D.marker i ≤ D.marker j) :
    ∀ q ∈ D.marks (N ∪ S) ∪ B.biUnion D.exits,
      D.SavesAt (D.LabTest j E S (D.screenPins E (U ∪ V) H) z) q := by
  subst S B
  let α := D.LabTest j E ((r.later F).image r.tag) (D.screenPins E (U ∪ V) H) z
  have hp : D.Present α H := LabTest.present _ _ _ _ _ _ _
  have hm : D.marks N ⊆ H := (biUnion_subset_biUnion_of_subset_left (fun i => D.readers (.input i))
    subset_union_left).trans (subset_union_left.trans hh)
  obtain ⟨hs,hf⟩ := a.restore_all r hn hT hE hu hm hz hl (α:=α) (fun _ h => h)
  intro q hq
  have he := hh hq
  rcases mem_union.mp hq with hq|hq
  · obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hq
    rcases mem_union.mp hi with hi|hi
    · exact hs _ (mem_biUnion.mpr ⟨_,hi,hr⟩)
    have hd : i ∈ D.doubles k X Y := by
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hi
      exact r.raw _ (a.fresh (mem_filter.mp hg).1)
    exact a.pay_direct hp he hd hr ⟨z i,fun _ h => h.2.2 i hi⟩
  obtain ⟨g,hg,hr⟩ := mem_biUnion.mp hq
  rcases mem_union.mp hg with h|h
  · exact a.pay_exit hp (a.direct (mem_inter.mp h).1) he hr (hf _ h)
  have ht := (mem_filter.mp h).1
  exact a.pay_exit hp (a.fresh ht) he hr (r.forced hp (fun _ h => h.2.2)
    (a.fresh ht) (hu (mem_union_right _ ht)) (mem_image_of_mem _ h) (hz _ h))

end FullBasin

end QGCT.Quantum.Residual.Frame
