module

public import QGCT.Quantum.PortsMatching

/-!
# Choosing one endpoint of every shared pair

Keep every ordinary label. A further label with two open steps is
kept when all its raw neighbors are nonordinary and larger than it.
Under two-pin resilience no gate can read two omitted labels of the
latter type.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Ports

variable {n : ℕ} {C : Circuit signature n 1} {E X : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j l : Fin n} {g h k r s : Fin C.size}

open Classical in
def selected (A : Finset (Gain C E)) :=
  univ.filter fun i => Label A i ∨
    (Stem A i ∧ ∀ j, Shared C i j → ¬ Label A j ∧ i < j)

@[simp] lemma mem_selected :
    i ∈ selected A ↔ Label A i ∨
      (Stem A i ∧ ∀ j, Shared C i j → ¬ Label A j ∧ i < j) := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

lemma retained (hi : i ∈ selected A) : Stem A i :=
  (mem_selected.mp hi).elim Label.stem And.left

lemma independent (f : Rigid A) : Independent A (selected A) := by
  refine ⟨f.toFrame,fun _ => retained,?_⟩
  intro i hi j hj g ei ej
  by_contra he
  have hh : Shared C i j := ⟨he,g,ei,ej⟩
  rcases mem_selected.mp hi with h | ⟨_,h⟩ <;>
    rcases mem_selected.mp hj with d | ⟨_,d⟩
  · exact he (f.unique_reader h d ei ej)
  · exact (d i hh.symm).1 h
  · exact (h j hh).1 d
  exact (lt_asymm (h j hh).2 (d i hh.symm).2)

lemma no_second_loss {f : BooleanFunction n} (hc : C.Computes interpretation (single f))
    (hr : Resilient f E 2) (a : Frame A)
    (hi : Stem A i) (hj : Stem A j) (ni : i ∉ selected A) (nj : j ∉ selected A)
    (eg : Reads C i g) (dg : Reads C j g) : i = j := by
  by_contra he
  have hh : Shared C i j := ⟨he,g,eg,dg⟩
  rcases lt_or_gt_of_ne he with ht | ht
  · apply ni
    apply mem_selected.mpr
    refine Or.inr ⟨hi,fun l hl => ?_⟩
    rw [← one_neighbor hc hr a hi hh hl]
    exact ⟨fun h => nj (mem_selected.mpr (Or.inl h)),ht⟩
  apply nj
  apply mem_selected.mpr
  refine Or.inr ⟨hj,fun l hl => ?_⟩
  rw [← one_neighbor hc hr a hj hh.symm hl]
  exact ⟨fun h => ni (mem_selected.mpr (Or.inl h)),ht⟩

end QGCT.Quantum.Ports
