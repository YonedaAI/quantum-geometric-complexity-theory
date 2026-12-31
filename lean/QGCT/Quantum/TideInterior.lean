module

public import QGCT.Quantum.TideCorrection

/-!
# The sign of every interior change before the first exterior change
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

def Moves (a b c d : Bool) := c ≠ d → c = a ∧ d = b

private theorem combine : ∀ a b c d f g r : Bool, Moves a b c d → Moves a b f g →
    Moves a b (operation r c f) (operation r d g) := by
  unfold Moves
  decide

def Earlier (J : Finset (D.PairedCut k e)) (x y : BitString n) (q : Fin C.size) :=
  ∀ v ∈ D.live, v < q → sig C v x ≠ sig C v y → v ∈ interiors J

theorem Packed.moves (p : Packed J) (ha : a ∈ J) (px : π x) (py : π y)
    (hx : Fixed x D.z a.pins) (hv : Varies x y (rawSet J)) (he : Earlier J x y q)
    (hg : g ∈ a.inside) (hl : g < q) :
    Moves (x a.pivot) (y a.pivot) (sig C g x) (sig C g y) := by
  induction g using WellFounded.induction (measure Fin.val).wf with
  | h g ih =>
    have hm (w) (hw : w ∈ (D.form g).deps) :
        Moves (x a.pivot) (y a.pivot) (traceAt C x w) (traceAt C y w) := by
      intro hn
      cases w with
      | input i =>
        have hi : i ∈ rawSet J := by_contra fun h => hn (hv _ h)
        obtain ⟨b,hb,hbi⟩ := mem_biUnion.mp hi
        obtain ⟨r,s,t,ht⟩ := a.mono _ hg
        have hq : g ∈ D.readers (.input i) := mem_filter.mpr ⟨D.binary_subset ht.binary,hw⟩
        have heq := p.site_unique hb ha (b.inputs hbi hq) (a.inside_sub hg)
        subst b
        rw [a.enters hg hq hbi]
        exact ⟨rfl,rfl⟩
      | gate v =>
        obtain ⟨ht,ho⟩ := D.prior _ _ hw
        obtain ⟨b,hb,hbv⟩ := mem_biUnion.mp (he _ ht (ho.trans hl) hn)
        obtain ⟨r,s,t,hu⟩ := a.mono _ hg
        have hq : g ∈ D.exits v := mem_filter.mpr ⟨D.binary_subset hu.binary,hw⟩
        have hb' : g ∈ b.region :=
          (union_subset_union (Subset.rfl) (subset_insert _ _)) (b.closed _ hbv hq)
        have heq := p.site_unique hb ha hb' (a.inside_sub hg)
        subst b
        exact ih _ ho hbv (ho.trans hl) hn
    obtain ⟨r,s,t,ht⟩ := a.mono _ hg
    have h := screenPins_gate hx (a.inside_sub hg)
    have hvar : Varies x y D.active := fun i hi => hv _ (fun h => hi (raw_active h))
    rw [ht.equation px h,ht.equation py (D.fixed_other hvar h)]
    exact combine _ _ _ _ _ _ _ (hm _ (mem_filter.mp ht.left).2)
      (hm _ (mem_filter.mp ht.right).2)

end PairedCut

end QGCT.Quantum.Residual.Frame
