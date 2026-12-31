module

public import QGCT.Quantum.TideAssign

/-!
# Keeping a target reader unchanged during a late projection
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

variable {L M : Finset (D.PairedCut k e)}
    {μ : Fin n → Fin n} {N : Fin n → Finset (Fin n)}

theorem transfer (a : D.PairedCut k e)
    (p : Packed (insert a J)) (ht : ∀ b ∈ J, a.stamp < b.stamp)
    (px : π x) (hx : ∀ b ∈ J, Fixed x D.z b.pins ∧ x b.mate = !x b.pivot)
    (hy : Varies x y (pivots J))
    (hh : ∀ z, Varies y z (mates J ∪ a.labels) → π z ∧ sig C D.out z = z a.pivot)
    (ha : Fixed x D.z a.pins) (hb : x a.mate = a.bit) :
    sig C a.outer x = x a.pivot := by
  have hm : a ∈ insert a J := mem_insert_self _ _
  have hne (b) (h : b ∈ J) : a ≠ b := fun he => (ht b h).ne (congrArg stamp he)
  have hd : Disjoint a.labels (rawSet J) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨b,hb,hbi⟩ := mem_biUnion.mp hj
    exact hne b hb (p.label_unique hm (mem_insert_of_mem hb) hi hbi)
  have ho : a.outer ∉ interiors J := by
    intro h
    obtain ⟨b,hb,h'⟩ := mem_biUnion.mp h
    exact hne b hb (p.site_unique hm (mem_insert_of_mem hb) a.outer_mem (b.inside_sub h'))
  have hJ := p.mono (subset_insert a J)
  have hz (z) (h : Varies y z (mates J)) : π z :=
    (hh _ (fun i hi => h i (fun e => hi (mem_union_left _ e)))).1
  obtain ⟨z,hz',hc⟩ := hJ.correct (fun _ h => (hx _ h).1) hy hz
  have hv := combined hy hz'
  have he (i) (h : i ∈ a.labels) := hv i (disjoint_left.mp hd h)
  have hp (u) (h : Varies z u a.labels) : π u ∧ sig C D.out u = u a.pivot := by
    apply hh
    intro i hi
    obtain ⟨hm,ha⟩ := notMem_union.mp hi
    exact (hz' _ hm).trans (h _ ha)
  have hcop := a.copy (screenPins_move ha raw_active hv) ((he _ a.mate_mem).symm.trans hb) hp
  refine Eq.trans ?_ (hcop.trans (he _ a.pivot_mem).symm)
  by_contra hn
  obtain ⟨b,hb,hl,_⟩ := hJ.delay px (hz _ hz') (fun _ h => (hx _ h).1)
    hv (fun _ h => (hx _ h).2) hc (D.binary_subset a.main.binary) ho hn
  exact (ht b hb).not_ge hl

end PairedCut

end QGCT.Quantum.Residual.Frame
