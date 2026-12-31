module

public import QGCT.Quantum.ChainExit
public import QGCT.Quantum.ScopeCover

/-!
# Masking all inputs with just one occurrence

In a resilient circuit a sole reader cannot have a different raw
operand. Its incoming wires will be suppressed and the gate treated
as a formal leaf in its own right. This applies to unary negations
as well as binary AND and OR gates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope

variable {n : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {f : BooleanFunction n}

structure Masking (C : Circuit signature n 1) (A : Finset (Fin n)) where
  S : Finset (Fin n)
  sub : S ⊆ A
  read : Readers C S
  unique : Function.Injective read.marker
  only : ∀ i : ↥S, ∀ a, ∀ j, (C.program.lines (read.marker i)).wires a = .input j → j = i.val
  multiple : ∀ i ∈ A \ S, 2 ≤ C.outDeg (.input i)
  out : Fin C.size
  output : C.outputs 0 = .gate out

theorem masking (hc : C.Computes interpretation (single f)) (hf : Resilient f A 1)
    (hA : 1 < A.card) : Nonempty (Masking C A) := by
  obtain ⟨out,ho⟩ := Unbranched.output_gate hc hf hA
  have used (i) : Unbranched.uses C (.input i) = C.outDeg (.input i) := by
    simp [Unbranched.uses,ho]
  let S := A.filter fun i => C.outDeg (.input i) = 1
  have single (i : ↥S) : Unbranched.uses C (.input i.val) = 1 :=
    (used _).trans (mem_filter.mp i.property).2
  have source (i : ↥S) : ∃ p : C.Slot, C.slotWire p = .input i.val :=
    Elimination.reader (by rw [← used,single]; decide)
  choose p hp using source
  let M : Readers C S := ⟨p,hp,fun i q hq => congrArg Sigma.fst
    ((Unbranched.one_use (hp i) (single i)).2 q hq)⟩
  have only (i : ↥S) (a) (j) (he : (C.program.lines (M.marker i)).wires a = .input j) :
      j = i.val := by
    have hs : (C.program.lines (M.marker i)).wires (M.slot i).2 = .input i.val := M.source i
    by_cases h : (M.slot i).2 = a
    · subst a
      exact Wire.input.inj (he.symm.trans hs)
    unfold Readers.marker at hs
    exact (Unbranched.no_direct_neighbor hc hf _ _ _ h
      (by rw [hs]; exact Unbranched.carries_input C (mem_filter.mp i.property).1)
      (by rw [hs]; exact single i) _ he).elim
  refine ⟨⟨S,filter_subset _ _,M,?_,only,?_,out,ho⟩⟩
  · intro i j h
    apply Subtype.ext
    have h' : ∃ a, (C.program.lines (M.marker i)).wires a = .input j.val := by
      rw [h]
      exact ⟨(M.slot j).2,M.source j⟩
    obtain ⟨a,ha⟩ := h'
    exact (only i a _ ha).symm
  intro i hi
  obtain ⟨hi,hs⟩ := mem_sdiff.mp hi
  have h : C.outDeg (.input i) ≠ 1 := fun h => hs (mem_filter.mpr ⟨hi,h⟩)
  have hu := Unbranched.input_used hc hf hi
  rw [used] at hu
  omega

theorem total_slots (C : Circuit signature n 1) : Fintype.card C.Slot ≤ 2*C.size := by
  simpa only [Circuit.Slot,Fintype.card_sigma,Fintype.card_fin,C.sum_outDeg] using
    C.sum_outDeg_le_of_fanInAtMost C.fanInAtMost_two

namespace Masking

variable (M : Masking C A)

theorem marked_card : M.read.marked.card = M.S.card := by
  rw [Readers.marked,card_image_of_injective _ M.unique]
  simp

theorem marked_input {p : C.Slot} (h : p.1 ∈ M.read.marked) {i : Fin n}
    (hi : C.slotWire p = .input i) : i ∈ M.S := by
  obtain ⟨j,_,he⟩ := mem_image.mp h
  have hx : ∃ a, (C.program.lines (M.read.marker j)).wires a = .input i := by
    rw [he]
    exact ⟨p.2,hi⟩
  obtain ⟨a,ha⟩ := hx
  exact (M.only j a i ha).symm ▸ j.property

theorem unmarked_input {p : C.Slot} (h : p.1 ∉ M.read.marked) {i : Fin n}
    (hi : C.slotWire p = .input i) : i ∉ M.S := by
  intro h'
  exact h ((M.read.sole ⟨i,h'⟩ p hi).symm ▸ M.read.marker_mem _)

end Masking

end QGCT.Quantum.Scope
