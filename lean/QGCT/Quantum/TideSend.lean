module

public import QGCT.Quantum.TidePins

/-!
# Using the projected graph to force the exposed reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m K k e t l : ℕ} {C : Circuit signature (m*m) 1}
    {π : BitString (m*m) → Prop} {i j : Fin (m*m)} {x y z : BitString (m*m)}
    {H F : Finset (Fin m)} {D : Frame C (allowed F) π} {g h q : Fin C.size}
    {a b : D.PairedCut k e} {L M T : Finset (D.PairedCut k e)}

open scoped Classical

namespace PairedCut

variable {μ : Fin (m*m) → Fin (m*m)} {N : Fin (m*m) → Finset (Fin (m*m))}


lemma transmit (a : D.PairedCut k e) (R : Marks F l)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (he : a.labels ⊆ eligible H) (hs : Packed (insert a L)) (hp : Prepared L μ N)
    (ht : ∀ b ∈ L, a.stamp < b.stamp)
    (hx : Mated π H R (pivots L) μ N D.z x)
    (hy : Fixed x D.z (a.request R H)) (hb : x a.mate = a.bit) : a.Test x := by
  obtain ⟨U,hu,hz,hm⟩ := hx.2 (fun _ h => hy _ (mem_union_right _ h))
  have h₁ : Fixed x D.z a.old := fun _ h =>
    hy _ (mem_union_left _ (mem_union_left _ h))
  have h₂ (j) (hj : j ∈ a.labels) : Fixed x D.z (R.flags j) := fun _ h =>
    hy _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,h⟩)))
  obtain ⟨y,hxy,hh⟩ := hm _ (he a.pivot_mem) (h₂ _ a.pivot_mem)
  obtain ⟨J,hJ,hU,hμ⟩ := hp.restrict hu
  have hJ' := hs.mono (insert_subset_insert a hJ)
  refine ⟨hx.1,h₁,hb,a.transfer hJ' (fun _ e => ht _ (hJ e)) hx.1 ?_
    (hU ▸ hxy) ?_ (fun _ h => h₁ _ (mem_union_left _ h)) hb⟩
  · intro b h
    have h' : b.pivot ∈ U := hU.symm ▸ mem_image_of_mem _ h
    obtain ⟨h₃,h₄⟩ := hp _ (hJ h)
    simpa only [h₃,h₄] using hz b.pivot h'
  intro u hv
  obtain ⟨pu,eq⟩ := hh a.labels he h₂ _ (by rw [hμ];exact hv)
  have h : traceAt C u (C.outputs 0) = directedHamiltonian m u := congrFun (hc u) 0
  rw [D.output] at h
  exact ⟨pu,h.trans eq⟩

end PairedCut

end QGCT.Quantum.Residual.Frame
