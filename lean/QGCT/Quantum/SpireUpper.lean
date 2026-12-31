module

public import QGCT.Quantum.SpireLeaves

/-!
# A three-input restriction leaves at most three users
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u : Fin C.size} {b : Bool}
    {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {f : Form (Wire n C.size)}
    {r s t l : Fin C.size} {α : Fin n}

open scoped Classical

theorem exhausted.capacity (a : D.exhausted P X Y) (ha : T ⊆ D.active)
    (hx : Disjoint X T) (hc : T.card = 3) (b : Bool) : (D.paid P Y T b).card ≤ 11 := by
  by_contra! hn
  let H := D.paid P Y T b
  have hp : D.Plan P T H ∅ H ∅ (fun _ => b) := by
    refine ⟨ha,filter_subset _ _,empty_subset _,disjoint_empty_right _,empty_subset _,le_rfl,
      by unfold H;omega,by omega,by simp,by simp,by simp,?_⟩
    intro g hg
    have hh := (mem_sdiff.mp hg).1
    obtain ⟨f,hl,hf,R,hR,hr,hv⟩ := (mem_filter.mp hh).2.2
    refine ⟨R,T,f,hR,hr,le_rfl,hc.le.trans (by decide),hl.ordinary,fun _ => hl,?_,hv⟩
    intro q hq
    have he := D.prior _ _ (hf hq)
    exact ⟨he.1,he.2,by simp,g,hh,hf hq⟩
  have he := a _ _ _ _ _ _ hp hx (by
    rw [union_empty]
    exact disjoint_right.mpr fun _ h => (mem_filter.mp h).2.1)
  rw [union_empty] at he
  change 11 < H.card at hn
  rw [he,card_empty] at hn
  omega

def core (D : Frame C A π) (i j α : Fin n) (q u : Fin C.size) :=
  D.marks (triad i j α) ∪ insert q (D.exits q ∪ D.exits u)

namespace Fork

variable (a : D.Fork k P X Y i j α g r h s t l q u b b)

include a

lemma held : D.FixedAt P (triad i j α) b 3 (.gate q) b :=
  FixedAt.spread a.bottom.fixed (insert_subset (by simp [triad]) (by simp [triad]))

lemma fixed : D.FixedAt P (triad i j α) b 5 (.gate u) b :=
  a.apex.constant a.toRules (a.entry.choose_spec.force a.toRules
    (D.raw _ _ (show α ∈ triad i j α by simp [triad]))) a.held

lemma core_paid : D.core i j α q u ⊆ D.paid P Y (triad i j α) b := by
  refine union_subset (a.marked_paid a.targets b) (insert_subset
    ((Saved.fixed a.held (by decide)).mem a.bottom.safe.clear) ?_)
  exact union_subset (fun _ h => a.earn (a.bottom.safe.step h).clear h a.held (by decide))
    (fun _ h => a.earn (a.safe.step h).clear h a.fixed (by decide))

lemma cap (ha : D.exhausted P X Y) :
    (D.paid P Y (triad i j α) b).card ≤ 11 :=
  ha.capacity (fun _ h => active_selected (mem_sdiff.mp (a.targets h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (a.targets h)).1) a.size b

lemma core_cost (he : Disjoint (D.exits q ∪ D.exits u) (D.marks (triad i j α))) :
    (D.core i j α q u).card = 7 + (D.exits q).card + (D.exits u).card := by
  have h₁ : q ∉ D.marks (triad i j α) :=
    fun h => (mem_sdiff.mp a.bottom.remaining).2 (marked_front a.targets h)
  have h₂ : q ∉ D.exits q ∪ D.exits u := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (exit_lt h).false
    exact (exit_lt a.apex.right).not_ge (exit_lt h).le
  have h₃ : Disjoint (D.marks (triad i j α)) (insert q (D.exits q ∪ D.exits u)) :=
    by rw [disjoint_insert_right]; exact ⟨h₁,he.symm⟩
  unfold core
  rw [card_union_of_disjoint h₃,card_insert_of_notMem h₂,
    card_union_of_disjoint a.disjoint,a.leaf_count]
  omega

lemma core_clear (he : Disjoint (D.exits q ∪ D.exits u) (D.marks (triad i j α)))
    (ha : D.exhausted P X Y) :
    (D.exits u).card ≤ 3 ∧ (3 ≤ (D.exits u).card → D.exits q = {u}) := by
  have h := (card_le_card a.core_paid).trans (a.cap ha)
  rw [a.core_cost he] at h
  have hp := card_pos.mpr (show (D.exits q).Nonempty from ⟨u,a.apex.right⟩)
  exact ⟨by omega,fun hh => (eq_of_subset_of_card_le
    (show {u} ⊆ D.exits q from singleton_subset_iff.mpr a.apex.right)
    (by rw [card_singleton];omega)).symm⟩

end Fork

end QGCT.Quantum.Residual.Frame
