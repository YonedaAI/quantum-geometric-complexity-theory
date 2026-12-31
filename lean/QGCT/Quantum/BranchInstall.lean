module

public import QGCT.Quantum.BranchMaximal

/-!
# Installing a plan and removing its unused layers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {x z : BitString n} {g h q : Fin C.size} {p : Wire n C.size}
    {Y Z H : Finset (Fin C.size)} {e : ℕ} {f : Form (Wire n C.size)} {L : Finset (Fin C.size)}
    {r : Fin C.size} {W : Finset (Fin C.size)}

open scoped Classical

def branchNext (P : ℕ) :=
  canopyNext P + 4*P + peelCost 9 (canopyNext P + 2*P)

namespace Plan

variable (a : D.Plan P X Y Z H W z)

include a

lemma activate :
    ∃ R Q f, (D.retire X z).Change (2*P+1) ∅ Y Z H z R Q f ∧
      ∀ g ∈ Y \ Z, ∀ p ∈ W, Wire.gate p ∉ (f g).deps := by
  let _ : Nonempty (Form (Wire n C.size)) := ⟨.pass (.fixed false)⟩
  choose! R Q f hu using a.edits
  let L := D.retire X z
  have hv (g) (hg : g ∈ Y \ Z) :
      L.Edit (2*P+1) ∅ Y Z H z g (R g ∪ Q g) ∅ (f g) := by
    obtain ⟨hr,hc,hq,ht,ho,hl,hp,hf⟩ := hu _ hg
    obtain ⟨hs,he⟩ := retire_pins (z:=z) a.active hr hq
    refine ⟨hs,(card_union_le _ _).trans (by omega),le_rfl,by simp,ho,hl,?_,
      fun x px h _ => hf x px (he x h).1 (he x h).2⟩
    intro q h
    obtain ⟨hl,hle,hn,hf⟩ := hp q h
    exact ⟨hl,hle,(notMem_union.mp hn).1,hf⟩
  have hb : L.Batch (2*P+1) ∅ Y Z H z := by
    exact ⟨empty_subset _,a.charged,a.dead,a.paid,by simp,a.work,(notMem_union.mp a.out).1,
      a.closes,fun g hg => ⟨_,_,_,hv g hg⟩⟩
  refine ⟨_,_,_,⟨hb,hv⟩,?_⟩
  intro g hg p hp h
  obtain ⟨_,_,_,_,_,_,ht,_⟩ := hu _ hg
  exact (ht _ h).2.2.1 (mem_union_right _ hp)

theorem install (ho : D.standard) (ha : D.aligned) (hk : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) :
    ∃ E : Frame C A π, E.standard ∧ E.aligned ∧ E.bounded (branchNext P) ∧
      E.Bound (branchNext P) ∧ E.live ⊆ D.live ∧ E.active = D.active \ X ∧
      E.mass.card + H.card + W.card ≤ D.mass.card := by
  obtain ⟨R,Q,f,h,hn⟩ := a.activate
  let F := h.apply.discard h.unused
  have hw : W ⊆ F.live := fun _ e => mem_sdiff.mpr ⟨D.mass_live (a.extra e),
    fun r => disjoint_left.mp a.apart (a.paid (a.dead r)) e⟩
  have hD : F.Layers 9 ∅ W := by
    obtain ⟨p,hp⟩ := a.earlier
    refine ⟨p,fun q hq => ⟨(hp _ hq).1,?_⟩⟩
    intro g hg
    obtain ⟨hg,he⟩ := mem_filter.mp hg
    change Wire.gate q ∈ (h.apply.erased Z g).deps at he
    change g ∈ h.apply.live \ Z at hg
    rw [erased,ite_eq_left hg] at he
    change Wire.gate q ∈ (if g ∈ Y \ Z then f g else D.form g).deps at he
    split at he
    · rename_i ha
      exact (hn _ ha _ hq he).elim
    rename_i ha
    exact Or.inr (((hp _ hq).2 _ (mem_filter.mpr ⟨(mem_sdiff.mp hg).1,he⟩)).resolve_left
      (fun h => ha (mem_sdiff.mpr ⟨h,(mem_sdiff.mp hg).2⟩)))
  have h₁ : F.bounded (P*2) := h.apply.discard_bounded h.unused (h.bounded hk ht)
  have h₂ : F.Bound (canopyNext P) := by
    have hp' : (D.retire X z).Bound (2*P+1) := fun g => (hp g).trans (by omega)
    exact fun g => (h.apply.discard_bound h.unused (h.bounded hk ht) (h.bound hp') g).trans
      (Nat.le_add_right _ _)
  obtain ⟨E,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := peel (P:=canopyNext P + 2*P)
    (fun g => (h₁ g).trans (by omega)) (fun g => (h₂ g).trans (by omega))
    (standard_discard h.unused (h.standard ho))
    (aligned_discard h.unused (h.aligned ha)) hD hw (notMem_union.mp a.out).2
  have h₃ : E.mass ⊆ D.mass \ (H ∪ W) := by
    intro g hg
    obtain ⟨hl,hw⟩ := mem_sdiff.mp (e₇ hg)
    obtain ⟨hm,hH⟩ := mem_sdiff.mp (h.budget (mass_discard h.unused hl))
    exact mem_sdiff.mpr ⟨hm,notMem_union.mpr ⟨hH,hw⟩⟩
  refine ⟨E,e₁,e₂,fun g => (e₃ g).trans (Nat.le_add_left _ _),
    fun g => (e₄ g).trans (Nat.le_add_left _ _),e₅.trans sdiff_subset,e₆.trans sdiff_empty,?_⟩
  have hc := card_sdiff_add_card_eq_card (union_subset (a.paid.trans a.charged) a.extra)
  rw [card_union_of_disjoint (a.apart.mono_left a.paid)] at hc
  have := card_le_card h₃
  omega

end Plan

end QGCT.Quantum.Residual.Frame
