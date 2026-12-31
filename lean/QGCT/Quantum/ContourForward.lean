module

public import QGCT.Quantum.ContourCredit

/-!
# Forcing all internal gates with one mixed assignment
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

lemma settled (hp : D.Present α H) (hu : U ∪ V ⊆ H)
    (hx : ∀ x, α x → Fixed x z T) (hz : ∀ g ∈ U, z (r.tag g) = r.bit g)
    (hg : g ∈ U ∪ V) : Settled C α (.gate g) := by
  induction g using WellFounded.induction (measure Fin.val).wf with
  | h g ih =>
    rcases mem_union.mp hg with he|he
    · exact r.forced hp hx (a.direct he) (hu hg)
        ((a.tags r) ▸ mem_image_of_mem r.tag he) (hz g he)
    obtain ⟨q,hq,u,hu',_,_,h⟩ := a.pair_at he
    exact h.fixed_at hp (hu hg) (ih _ (exit_lt h.left) hq) (ih _ (exit_lt h.right) hu')

omit a in
def gain (D : Frame C A π) (F : Finset (Fin C.size)) (T : Finset (Fin n)) :=
  (F \ D.marks T) ∪ (F ∩ D.marks T).biUnion D.exits

lemma clear_gain (hg : g ∈ gain D F T) : D.Clear Y g := by
  rcases mem_union.mp hg with h|h
  · exact (safe_front (a.fresh (mem_sdiff.mp h).1)).clear
  obtain ⟨q,hq,hh⟩ := mem_biUnion.mp h
  exact ((safe_front (a.fresh (mem_inter.mp hq).1)).step hh).clear

lemma separate_gain : Disjoint (gain D F T) (D.marks T ∪ V) := by
  apply disjoint_left.mpr
  intro g hg h
  rcases mem_union.mp hg with hg|hg
  · obtain ⟨ht,hn⟩ := mem_sdiff.mp hg
    exact a.below_clear ((mem_union.mp h).resolve_left hn) (a.fresh ht)
  obtain ⟨q,hq,hh⟩ := mem_biUnion.mp hg
  obtain ⟨ht,hn⟩ := mem_sdiff.mp (a.gate_out (mem_inter.mp hq).1 hh)
  exact (mem_sdiff.mp ht).2 (marked_front a.targets ((mem_union.mp h).resolve_right hn))

lemma forward_at (hp : D.Present α H) (hu : D.marks T ∪ V ⊆ H)
    (hx : ∀ x, α x → Fixed x z T) (hz : ∀ g ∈ U, z (r.tag g) = r.bit g)
    (hg : g ∈ H) (he : g ∈ (D.marks T ∪ V) ∪ gain D F T) : D.SavesAt α g := by
  have ht := fun {g} => a.settled r hp (union_subset_union a.marks le_rfl |>.trans hu)
    hx hz (g:=g)
  have hf (i) (hi : i ∈ T) : Settled C α (.input i) :=
    ⟨z i,fun _ h => hx _ h _ hi⟩
  rcases mem_union.mp he with he|he
  · rcases mem_union.mp he with h|h
    · obtain ⟨i,hi,hr⟩ := mem_biUnion.mp h
      exact a.pay_direct hp hg (a.targets hi) hr (hf _ hi)
    exact (ht (mem_union_right _ h)).saves D
  rcases mem_union.mp he with he|he
  · have h := (mem_sdiff.mp he).1
    obtain ⟨q,hq,hh⟩ := a.from_inside h
    exact (a.controlled r h hh).swap.simplify hp hg (ht (mem_union_right _ hq))
  obtain ⟨q,hq,hh⟩ := mem_biUnion.mp he
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hq
  obtain ⟨v,hv,h₃⟩ := a.from_inside h₁
  obtain ⟨i,hi,h₄⟩ := mem_biUnion.mp h₂
  have h₅ := r.identify a.toRegular (a.fresh h₁) (a.targets hi) h₄
  exact a.pay_exit hp (a.fresh h₁) hg hh ((a.controlled r h₁ h₃).fixed_at hp
    (hu (mem_union_left _ h₂)) (h₅.symm ▸ hf _ hi) (ht (mem_union_right _ hv)))

end FullBasin

end QGCT.Quantum.Residual.Frame
