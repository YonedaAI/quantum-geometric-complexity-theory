module

public import QGCT.Quantum.SpireTrigger

/-!
# The six direct readers of three homogeneous leaves
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u : Fin C.size} {w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {e : ℕ} {r s t l : Fin C.size} {α : Fin n}

open scoped Classical

def triad (i j α : Fin n) : Finset (Fin n) := {i,j,α}

namespace Fork

variable (a : D.Fork k P X Y i j α g r h s t l q u b b)

include a

lemma diff : i ≠ α := by
  intro he
  subst α
  have hg := a.bottom.incoming.choose_spec
  obtain ⟨w,hw⟩ := a.entry
  have hh := a.third.first
  rw [a.toRules.twins a.bottom.left a.bottom.first] at hh
  rcases mem_insert.mp hh with rfl|h
  · have ht := a.only_exit a.bottom.left a.bottom.first a.bottom.site.left
    have e : u ∈ D.exits t := a.apex.left
    rw [ht,mem_singleton] at e
    exact (exit_lt a.apex.right).ne e.symm
  obtain rfl := mem_singleton.mp h
  obtain ⟨_,hp⟩ := a.other a.bottom.left a.bottom.first hg
  have := hw.bit hp
  cases b <;> cases this

lemma size : (triad i j α).card = 3 := by simp [triad,a.bottom.ne,a.diff,a.swap.diff]

lemma targets : triad i j α ⊆ D.doubles k X Y :=
  insert_subset (double_of_twins a.bottom.left a.bottom.first)
    (insert_subset (double_of_twins a.bottom.right a.bottom.second)
      (singleton_subset_iff.mpr (double_of_twins a.upper a.third)))

lemma leaves : D.marks (triad i j α) = {g,r,h,s,t,l} := by
  unfold triad marks
  rw [biUnion_insert,biUnion_insert,singleton_biUnion,
    a.toRules.twins a.bottom.left a.bottom.first,a.toRules.twins a.bottom.right a.bottom.second,
    a.toRules.twins a.upper a.third]
  ext w
  simp only [mem_union,mem_insert,mem_singleton]
  tauto

lemma leaf_count : (D.marks (triad i j α)).card = 6 := by
  have h := independent.count a.toRegular.independent a.targets
  rw [a.size] at h
  apply Nat.le_antisymm _ h
  rw [a.leaves]
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))))))

lemma before : g ∉ D.exits q ∪ D.exits u := by
  intro e
  have lt := exit_lt a.bottom.site.left
  rcases mem_union.mp e with h|h
  · exact lt.not_ge (exit_lt h).le
  exact lt.not_ge ((exit_lt a.apex.right).trans (exit_lt h)).le

lemma top_before : t ∉ D.exits q ∪ D.exits u := by
  intro e
  exact (exit_lt a.apex.left).not_ge (exit_lt ((mem_union.mp e).resolve_left a.no_chain)).le

lemma return_cases (hn : ¬Disjoint (D.exits q ∪ D.exits u) (D.marks (triad i j α))) :
    r ∈ D.exits q ∪ D.exits u ∨ s ∈ D.exits q ∪ D.exits u ∨
      l ∈ D.exits q ∪ D.exits u := by
  obtain ⟨w,hw,he⟩ := not_disjoint_iff.mp hn
  rw [a.leaves] at he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (a.before hw).elim
  · exact Or.inl hw
  · exact (a.swap.before hw).elim
  · exact Or.inr (Or.inl hw)
  · exact (a.top_before hw).elim
  exact Or.inr (Or.inr hw)

end Fork

end QGCT.Quantum.Residual.Frame
