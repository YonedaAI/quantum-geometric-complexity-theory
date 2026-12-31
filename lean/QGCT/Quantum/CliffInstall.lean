module

public import QGCT.Quantum.CliffHarvest

/-!
# Realizing a family of restrictions before the pivot projection
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {x z : BitString n} {g h q : Fin C.size} {w : Wire n C.size} {T : Finset (Fin n)} {e : ℕ}
    {L : Finset (Fin C.size)}

open scoped Classical

variable {E : Frame C A π} {R R' : Finset (Fin n)}
variable {J J' : Finset (Fin C.size)}

namespace Probe

variable (a : D.Probe k P T)

include a

lemma activate :
    ∃ f R Q, (D.retire a.assigned a.bits).Change (2*P+1) ∅ a.paid ∅ a.paid
      a.bits R Q f ∧ (∀ g ∈ a.paid, (f g).deps ⊆ (D.form g).deps) ∧
      ∀ g ∈ a.disable, (f g).deps = ∅ := by
  let _ : Nonempty (Form (Wire n C.size)) := ⟨.pass (.fixed false)⟩
  let L := D.retire a.assigned a.bits
  have edit (g) (hg : g ∈ a.paid) :
      ∃ f R, L.Edit (2*P+1) ∅ a.paid ∅ a.paid a.bits g R ∅ f ∧
        f.deps ⊆ (D.form g).deps ∧ (g ∈ a.disable → f.deps = ∅) := by
    obtain ⟨f,hf,hd,h,R,hR,hr,Q,hQ,hq,hv⟩ := a.edits _ hg
    obtain ⟨hs,he⟩ := retire_pins (z:=a.bits) (subset_union_left.trans a.active) hR hQ
    refine ⟨f,R ∪ Q,⟨hs,(card_union_le _ _).trans (by omega),le_rfl,by simp,hf.ordinary,
      fun _ => hf,?_,fun x px h _ => hv x px (he x h).1 (he x h).2⟩,hd,h⟩
    intro q hq
    have hp := D.prior g q (hd hq)
    exact ⟨hp.1,hp.2,notMem_empty _,g,hg,hd hq⟩
  choose! f R hu using edit
  have hb : L.Batch (2*P+1) ∅ a.paid ∅ a.paid a.bits :=
    ⟨empty_subset _,a.charge,empty_subset _,le_rfl,by simp,by omega,notMem_empty _,
      by simp,fun g hg => ⟨_,_,_,(hu g (mem_sdiff.mp hg).1).1⟩⟩
  exact ⟨f,R,fun _ => ∅,⟨hb,fun g hg => (hu g (mem_sdiff.mp hg).1).1⟩,
    fun _ hg => (hu _ hg).2.1,fun _ h => (hu _ (a.kills h)).2.2 h⟩

theorem install (ho : D.standard) (ha : D.aligned) (hb : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) (hK : 32*P+14 ≤ K) :
    ∃ E : Frame C A π, E.standard ∧ E.aligned ∧ E.bounded K ∧ E.Bound K ∧
      E.active ⊆ D.active ∧ E.active.card + T.card = D.active.card ∧
      E.mass.card + 3*T.card ≤ D.mass.card ∧ E.Interlocks k 9 a.label a.gate T := by
  obtain ⟨f,R,Q,e,hd,hc⟩ := a.activate
  let E := e.apply
  have hp' : (D.retire a.assigned a.bits).Bound (2*P+1) := fun g => (hp g).trans (by omega)
  have hact : E.active = D.active \ a.assigned := sdiff_empty
  refine ⟨E,e.standard ho,e.aligned ha,fun g => (e.bounded hb ht g).trans (by omega),
    fun g => (e.bound hp' g).trans (by omega),hact.symm ▸ sdiff_subset,?_,?_,?_⟩
  · rw [hact,← a.price]
    exact card_sdiff_add_card_eq_card (subset_union_left.trans a.active)
  · have hmass : E.mass ⊆ D.mass \ a.paid := by simpa using
      (show E.mass \ ∅ ⊆ D.mass \ a.paid from e.budget)
    rw [← a.gain]
    exact (Nat.add_le_add_right (card_le_card hmass) _).trans_eq
      (card_sdiff_add_card_eq_card a.charge)
  have eq (g) (hg : g ∉ a.paid) : E.form g = D.form g :=
    ite_eq_right (fun h => hg (mem_sdiff.mp h).1)
  have revised (g) (hg : g ∈ a.paid) : E.form g = f g :=
    ite_eq_left (mem_sdiff.mpr ⟨hg,notMem_empty _⟩)
  apply a.later
  refine ⟨?_,rfl,rfl,fun w => (e.expense_eq w).le,?_,
    fun _ h => eq _ (disjoint_right.mp a.clear h),
    fun _ h => by rw [revised _ (a.kills h),hc _ h]⟩
  · rw [hact]
    exact fun _ h => mem_sdiff.mpr
      ⟨a.active (mem_union_right _ h),disjoint_right.mp a.apart h⟩
  intro w g h
  obtain ⟨hl,he⟩ := mem_filter.mp h
  by_cases hg : g ∈ a.paid
  · rw [revised _ hg] at he
    exact mem_filter.mpr ⟨hl,hd _ hg he⟩
  rw [eq _ hg] at he
  exact mem_filter.mpr ⟨hl,he⟩

end Probe

end QGCT.Quantum.Residual.Frame
