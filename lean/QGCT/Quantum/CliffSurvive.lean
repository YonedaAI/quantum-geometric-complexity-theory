module

public import QGCT.Quantum.CliffSeparate

/-!
# Screening one incoming label after disabling the third user
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ} {U V : Finset (Fin C.size)}
    {r s t l : Fin C.size} {α : Fin n} {a₁ : Fin C.size} {F : Finset (Fin C.size)}

open scoped Classical

variable {E : Frame C A π} {R R' : Finset (Fin n)}
variable {J J' : Finset (Fin C.size)}

namespace Trident

variable (a : D.Trident k P X Y T U V F v i j α g h l q u r s t b)

include a

lemma exit_uses : D.readers (.input j) ⊆ D.exits v := by
  rw [a.twins a.exit_label a.both]
  exact (insert_subset a.first (singleton_subset_iff.mpr a.second)).trans a.top_only.le

lemma interior_cost (hg : a₁ ∈ insert g V) : D.expense (.gate a₁) ≤ k := by
  rcases mem_insert.mp hg with rfl|e
  · exact selected_cheap a.heavy a.self_label a.entry.first
  by_contra! h
  exact (a.clear e).free (a.heavy (mem_filter.mpr ⟨(mem_sdiff.mp (a.middle e)).1,
    h.trans_le (Nat.le_add_right _ _)⟩))

lemma enters (e : D.Scene E {i,j} {l,h,q,u} {r}) :
    E.marks {i,j} ⊆ insert g V ∪ {h,q,u} := by
  intro w hw
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp hw
  have hn := e.uses _ he
  rcases mem_insert.mp hd with rfl|e'
  · rw [a.twins a.self_label a.entry] at hn
    rcases mem_insert.mp hn with rfl|eq
    · exact mem_union_left _ (mem_insert_self _ _)
    exact mem_union_right _ (mem_insert.mpr (Or.inl (mem_singleton.mp eq)))
  rw [mem_singleton.mp e',a.twins a.exit_label a.both] at hn
  exact mem_union_right _ (mem_insert_of_mem hn)

lemma closure (e : D.Scene E {i,j} {l,h,q,u} {r}) (hg : a₁ ∈ insert g V) :
    E.exits a₁ ⊆ insert g V ∪ {h,q,u} := by
  intro w hw
  have hn : w ∈ D.exits a₁ := e.uses _ hw
  rcases mem_insert.mp hg with rfl|hg
  · exact mem_union_left _ (mem_insert_of_mem (a.users _ a.read hn))
  rcases mem_union.mp (a.plain a.repeat_top hg hn) with hf|hv
  · rw [a.full_set] at hf
    have hh : w ≠ r := fun eq => e.removed (mem_singleton.mpr eq) hw
    exact mem_union_right _ (mem_insert_of_mem ((mem_insert.mp hf).resolve_left hh))
  exact mem_union_left _ (mem_insert_of_mem hv)

/-- The screened region is just the chosen leaf and the five internal
gates. None of the other leaves needs protection against later edits. -/
lemma survives (e : D.Scene E {i,j} {l,h,q,u} {r}) : Nonempty (E.Interlock k 9 i j l) := by
  obtain ⟨d₁,h₁⟩ := a.two (safe_reader a.self_label a.entry.second).clear.mass
    a.entry.second (a.source a.entry.second) (by simp)
  obtain ⟨d₂,h₂⟩ := a.two (safe_reader a.exit_label a.both.first).clear.mass
    a.both.first (a.exit_uses a.both.first) (by simp)
  obtain ⟨d₃,h₃⟩ := a.two (safe_reader a.exit_label a.both.second).clear.mass
    a.both.second (a.exit_uses a.both.second) (by simp)
  have hj : ∀ w ∈ E.readers (.input j), v < w := fun _ h =>
    exit_lt (a.exit_uses (e.uses _ h))
  refine ⟨⟨insert g V,h,q,u,v,d₁,d₂,d₃,e.active,?_,fun _ h =>
    (e.cost _).trans (a.interior_cost h),?_,a.i_ne_j,?_,hj,e.copies (by simp) h₁,
    e.copies (by simp) h₂,e.copies (by simp) h₃,a.enters e,fun _ h => a.closure e h,
    ?_,e.charge (by simp) a.bolt.mass⟩⟩
  · exact fun _ h => (e.cost _).trans (affordable (mem_sdiff.mp (a.selected_pair h)).1)
  · exact (card_insert_le _ _).trans (by rw [a.five];decide)
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact fun _ h => exit_lt (a.source (e.uses _ h))
    exact fun _ h => a.time.trans (hj _ h)
  rw [e.output]
  intro h
  rcases mem_insert.mp h with eq|h
  · exact (safe_front (a.direct a.read)).clear.out eq.symm
  exact (a.clear h).out rfl

end Trident

end QGCT.Quantum.Residual.Frame
