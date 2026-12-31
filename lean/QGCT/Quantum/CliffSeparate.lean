module

public import QGCT.Quantum.CliffTriple

/-!
# Separating the three immediate savings from the four protected forms
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {g h q u v : Fin C.size} {p : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r s t l : Fin C.size} {α : Fin n} {a₁ a₂ : Fin C.size} {F : Finset (Fin C.size)}

open scoped Classical

variable {E : Frame C A π} {R R' : Finset (Fin n)}
variable {J J' : Finset (Fin C.size)}

namespace Trident

variable (a : D.Trident k P X Y T U V F v i j α g h l q u r s t b)

include a

lemma self_label : i ∈ D.selected k X Y := (mem_sdiff.mp (a.targets a.leaf)).1

lemma exit_label : j ∈ D.selected k X Y := (mem_sdiff.mp a.label).1

lemma repeat_top : D.Repeated k X Y (D.exits v) := a.top_only ▸ a.paired

lemma i_ne_j : i ≠ j := ne_of_mem_of_not_mem a.leaf
  (a.twin_fresh a.label a.first a.second a.both)

lemma i_ne_raw : i ≠ α := by
  intro e
  have hf : r ∈ D.perimeter k X Y V := by
    have := a.extra
    rw [a.border] at this
    exact (mem_sdiff.mp this).1
  have hm : r ∈ D.marks T := mem_biUnion.mpr ⟨_,a.leaf,e.symm ▸ a.fork.first⟩
  exact disjoint_left.mp (a.leaves_clear a.repeat_top).2 hf hm

lemma j_ne_raw : j ≠ α := by
  intro e
  have h : r ∈ D.readers (.input j) := e.symm ▸ a.fork.first
  rw [a.twins a.exit_label a.both] at h
  exact a.third h

lemma separates : Disjoint ({α} : Finset _) {i,j} := by simp [a.i_ne_raw.symm,a.j_ne_raw.symm]

lemma time : l < v := (exit_lt (a.source a.entry.first)).trans (a.early a.latest a.read)

lemma later : v < t := (exit_lt a.force.right).trans (exit_lt a.following)

lemma outer_readers : ({h,q,u} : Finset _) ⊆ D.marks {i,j} := by
  refine insert_subset (mem_biUnion.mpr ⟨i,by simp,a.entry.second⟩)
    (insert_subset (mem_biUnion.mpr ⟨j,by simp,a.both.first⟩)
      (singleton_subset_iff.mpr (mem_biUnion.mpr ⟨j,by simp,a.both.second⟩)))

lemma selected_pair : ({i,j} : Finset _) ⊆ D.doubles k X Y :=
  insert_subset (a.targets a.leaf) (singleton_subset_iff.mpr a.label)

lemma spare (e : D.Twins α a₁ a₂) : a₁ ∉ ({l,h,q,u} : Finset _) := by
  intro ht
  rcases mem_insert.mp ht with eq|hh
  · have he := a.external (front_of_twins a.raw e) (eq.symm ▸ a.source a.entry.first)
    exact (mem_sdiff.mp he).2 (a.direct a.read)
  exact independent.absent a.toRegular.independent a.selected_pair a.raw e
    (by simp [a.i_ne_raw.symm,a.j_ne_raw.symm]) (a.outer_readers hh)

lemma apart : Disjoint ({r,s,t} : Finset _) {l,h,q,u} := by
  apply disjoint_left.mpr
  intro p hp hh
  rcases mem_insert.mp hp with rfl|hh'
  · exact a.spare a.fork hh
  rcases mem_insert.mp hh' with rfl|e
  · exact a.spare a.fork.swap hh
  rw [mem_singleton.mp e] at hh
  have he := a.external (a.fresh a.extra) a.following
  have hm := (mem_insert.mp hh).resolve_left (a.time.trans a.later).ne'
  exact (mem_sdiff.mp he).2 (marked_front a.selected_pair (a.outer_readers hm))

lemma permissions (e : a₁ ∈ ({r,s,t} : Finset _)) : D.Clear Y a₁ := by
  simp only [mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl
  · exact (safe_reader a.raw a.fork.first).clear
  · exact (safe_reader a.raw a.fork.second).clear
  exact ((safe_reader a.raw a.fork.first).step a.following).clear

lemma locked (e : a₁ ∈ ({l,h,q,u} : Finset _)) : D.Clear Y a₁ := by
  rcases mem_insert.mp e with rfl|e
  · exact a.bolt
  exact (safe_front (marked_front a.selected_pair (a.outer_readers e))).clear

end Trident

end QGCT.Quantum.Residual.Frame
