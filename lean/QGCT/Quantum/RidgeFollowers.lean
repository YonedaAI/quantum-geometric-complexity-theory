module

public import QGCT.Quantum.RidgePaint

/-!
# A simultaneous lower bound on paid successors
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {b : Bool} {Y H : Finset (Fin C.size)}
    {S T : Finset (Fin n)} {e : ℕ} {U V L : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Coated

variable (a : D.Coated k P X Y S T b U V F)

include a

lemma first_site (hg : g ∈ F) (hf : D.FixedAt (8*P) S b 3 (.gate g) b)
    (hu : u ∈ D.exits g) : u ∈ Quad.extra D P Y S b V F :=
  a.away (a.gate_out hg hu) (a.grade.earn ((safe_front (a.fresh hg)).step hu).clear hu hf (by decide))

end Coated

namespace Painted

variable (a : D.Painted k P X Y S T b U V F)

include a

lemma second_site (hg : g ∈ F) (hh : h ∈ F) (ne : g ≠ h)
    (hf : D.FixedAt (8*P) S b 3 (.gate g) b) (hp : D.FixedAt (8*P) S b 3 (.gate h) b)
    (hu : u ∈ D.exits g) (he : u ∈ D.exits h) :
    D.FixedAt (8*P) S b 7 (.gate u) b ∧
    ∃ v ∈ Quad.extra D P Y S b V F, v ∈ D.exits u ∧ v ∈ D.rest k X Y \ V := by
  have hq := (safe_front (a.fresh hg)).step hu
  obtain ⟨_,hv⟩ := a.two hq.clear.mass hu he (fun e => ne (Wire.gate.inj e.symm))
  have hfx := hv.constant a.grade hf hp
  have hr := a.gate_out hg hu
  obtain ⟨v,hv,hd⟩ := a.merged (mem_sdiff.mp hr).1 (a.fresh hg) (a.fresh hh) ne (feeds hu) (feeds he)
  have hv' : v ∈ D.exits u := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hd⟩
  have h₁ := a.charge hr hv' hv
  exact ⟨hfx,v,a.away h₁ (a.grade.earn (hq.step hv').clear hv' hfx (by decide)),hv',h₁⟩

lemma occupied (hH : H ⊆ F) (hs : ∀ g ∈ H, D.FixedAt (8*P) S b 3 (.gate g) b) :
    2*H.card ≤ 3*(Quad.extra D P Y S b V F).card := by
  let L := Quad.extra D P Y S b V F
  have hl : L ⊆ D.live := fun _ h => D.mass_live (mem_filter.mp (mem_sdiff.mp h).1).1
  have hd : Disjoint H L := disjoint_right.mpr fun _ h he =>
    (mem_sdiff.mp h).2 (mem_union_left _ (mem_union_right _ (hH he)))
  refine D.occupied hl hd ?_ ?_
  · intro g hg
    obtain ⟨q,hq⟩ := a.exit (safe_front (a.fresh (hH hg))).clear
    exact ⟨q,mem_inter.mpr ⟨hq,a.first_site (hH hg) (hs _ hg) hq⟩⟩
  intro q hq hc
  obtain ⟨g,hg,h,hh,ne⟩ := one_lt_card.mp hc
  obtain ⟨hg,he⟩ := mem_filter.mp hg
  obtain ⟨hh,hf⟩ := mem_filter.mp hh
  obtain ⟨_,v,hv,hu,_⟩ := a.second_site (hH hg) (hH hh) ne (hs _ hg) (hs _ hh)
    (mem_filter.mpr ⟨hl hq,he⟩) (mem_filter.mpr ⟨hl hq,hf⟩)
  exact ⟨v,mem_inter.mpr ⟨hu,hv⟩⟩

lemma capacity :
    2*(F ∩ D.marks S).card ≤ 3*(Quad.extra D P Y S b V F).card :=
  a.occupied inter_subset_left fun _ h =>
    a.sink_fixed (mem_inter.mp h).1 (Or.inl (mem_inter.mp h).2)

lemma upper : F.card ≤ 6 := by
  have := a.capacity
  have := a.pressure
  have := a.returns
  have := (card_le_card a.chosen).trans_eq a.size
  omega

lemma slim (hs : S.card ≤ 4) : F.card ≤ 4 := by
  have := a.capacity
  have := a.pressure
  have : (F ∩ D.marks S).card ≤ F.card := card_le_card inter_subset_left
  omega

end Painted

end QGCT.Quantum.Residual.Frame
