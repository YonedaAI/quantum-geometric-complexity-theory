module

public import QGCT.Quantum.GateColors
public import QGCT.Quantum.GateElimination

/-!
# Inputs feeding only a single gate

Choose one argument slot for each protected variable. When that gate
is its only reader, fixing the variable to a controlling value masks
the gate. Two protected variables cannot have the same sole reader.
Repeated occurrences within one gate are allowed.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}

structure Readers (C : Circuit signature n 1) (E : Finset (Fin n)) where
  slot : ↥E → C.Slot
  source : ∀ i : ↥E, C.slotWire (slot i) = .input i.val
  sole : ∀ i : ↥E, ∀ p : C.Slot, C.slotWire p = .input i.val → p.1 = (slot i).1

lemma readers_exist (hc : C.Computes interpretation (single f)) (hf : Resilient f E 1)
    (he : 1 < E.card) (hu : ∀ i ∈ E, ∀ p q : C.Slot,
      C.slotWire p = .input i → C.slotWire q = .input i → p.1 = q.1) : Nonempty (Readers C E) := by
  obtain ⟨g, hg⟩ := Unbranched.output_gate hc hf he
  have h (i : ↥E) : ∃ p : C.Slot, C.slotWire p = .input i.val := by
    have hd := Unbranched.input_used hc hf i.property
    have hne : Wire.input i.val ≠ C.outputs 0 := by rw [hg]; simp
    rw [Unbranched.uses, ite_eq_right hne, add_zero] at hd
    exact Elimination.reader (Nat.ne_of_gt hd)
  choose p hp using h
  exact ⟨⟨p, hp, fun i q hq => hu _ i.property q (p i) hq (hp i)⟩⟩

namespace Readers

variable (R : Readers C E)

def marker (i : ↥E) : Fin C.size := (R.slot i).1

def marked : Finset (Fin C.size) := univ.image R.marker

lemma marker_mem (i : ↥E) : R.marker i ∈ R.marked :=
  mem_image_of_mem _ (mem_univ _)

lemma eq_marker (i : ↥E) (g : Fin C.size) (a : Fin (signature.Arity (C.program.lines g).op))
    (ha : (C.program.lines g).wires a = .input i.val) : g = R.marker i :=
  R.sole i ⟨g,a⟩ ha

lemma mask_exists (i : ↥E) :
    ∃ b, ∀ x y : BitString n, x i.val = b → y i.val = b →
      C.program.trace interpretation x (.gate (R.marker i)) =
      C.program.trace interpretation y (.gate (R.marker i)) := by
  obtain ⟨b, c, h⟩ := Elimination.force_gate (C.program.lines (R.slot i).1).op (R.slot i).2
  have hv (x : BitString n) (hx : x i.val = b) :
      C.program.trace interpretation x (.gate (R.marker i)) = c := by
    rw [marker, C.program.trace_gate]
    apply h
    change C.program.trace interpretation x (C.slotWire (R.slot i)) = b
    rw [R.source i]
    exact hx
  exact ⟨b, fun x y hx hy => (hv x hx).trans (hv y hy).symm⟩

def setting (i : Fin n) : Bool :=
  if hi : i ∈ E then (R.mask_exists ⟨i,hi⟩).choose else false

lemma masked (i : ↥E) (x y : BitString n) (hx : x i.val = R.setting i.val)
    (hy : y i.val = R.setting i.val) :
    C.program.trace interpretation x (.gate (R.marker i)) =
      C.program.trace interpretation y (.gate (R.marker i)) := by
  simp only [setting, dite_eq_left i.property] at hx hy
  exact (R.mask_exists i).choose_spec x y hx hy

theorem marker_injective (hc : C.Computes interpretation (single f)) (hf : Resilient f E 1)
    (he : 1 < E.card) : Function.Injective R.marker := by
  intro i j h
  apply Subtype.ext
  by_contra hne
  obtain ⟨x, y, hx, hy, hxy, hne'⟩ := hf.fixed i.property hne (R.setting j.val)
  obtain ⟨g, hg⟩ := Unbranched.output_gate hc hf he
  have heval : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine Unbranched.unchanged_outside (U := {.input i.val}) (w := .input i.val)
      (Set.mem_singleton _) (fun _ hp => Or.inl hp) hxy ?_ (C.outputs 0) (by rw [hg]; simp)
    intro p hp
    rw [show p.1 = R.marker i from R.sole i p hp, h]
    exact R.masked j x y hx hy
  rw [hc, hc, single_apply, single_apply] at heval
  exact hne' heval

theorem card_marked (hc : C.Computes interpretation (single f)) (hf : Resilient f E 1)
    (he : 1 < E.card) : R.marked.card = E.card := by
  rw [marked, card_image_of_injective _ (R.marker_injective hc hf he)]
  simp

/-- All arguments other than the chosen primary slot coincide with
this wire. For a unary gate the condition is vacuous. -/
lemma other_exists (i : ↥E) :
    ∃ w : Wire n C.size, ∀ a : Fin (signature.Arity (C.program.lines (R.marker i)).op),
      a ≠ (R.slot i).2 → (C.program.lines (R.marker i)).wires a = w := by
  by_cases h : ∃ a : Fin (signature.Arity (C.program.lines (R.marker i)).op), a ≠ (R.slot i).2
  · obtain ⟨a, ha⟩ := h
    refine ⟨(C.program.lines (R.marker i)).wires a, fun b hb => ?_⟩
    rw [(Unbranched.exhaust_pair a (R.slot i).2 ha b).resolve_right hb]
  exact ⟨.input i.val, fun a ha => (h ⟨a, ha⟩).elim⟩

def other (i : ↥E) : Wire n C.size := (R.other_exists i).choose

lemma argument (i : ↥E) (a : Fin (signature.Arity (C.program.lines (R.marker i)).op)) :
    (C.program.lines (R.marker i)).wires a = .input i.val ∨
    (C.program.lines (R.marker i)).wires a = R.other i := by
  by_cases h : a = (R.slot i).2
  · subst a
    exact Or.inl (R.source i)
  exact Or.inr ((R.other_exists i).choose_spec _ h)

end Readers
end QGCT.Quantum.Components
