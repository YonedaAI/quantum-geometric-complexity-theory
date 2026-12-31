module

public import QGCT.Quantum.BridgeSynthesis

/-!
# Early single readers on addressable inputs

An AND or OR which alone reads a variable must transmit that bit
whenever some later address can make it pivotal. It also transmits
the bit at its own controlling setting. This conclusion is about
actual values on the original circuit, irrespective of sharing.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Components QGCT.Quantum.Scope QGCT.Quantum.Unbranched

namespace QGCT.Quantum.Bridge

variable {n m : ℕ} {C : Circuit signature n 1} {E W L : Finset (Fin n)}

def Binary (op : Op) : Prop := op = .and ∨ op = .or

def blocking (op : Op) : Bool :=
  match op with
  | .or => true
  | _ => false

private lemma blocks {op : Op} (hb : Binary op) (a : Fin (signature.Arity op))
    (v : Fin (signature.Arity op) → Bool) (h : v a = blocking op) :
    interpretation op v = blocking op := by
  rcases hb with rfl | rfl <;>
    rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) a) with rfl | rfl <;>
    simp [blocking] at h <;> simp [interpretation,blocking,h]

def filteredGate (R : Readers C E) (i : Fin n) :=
  if hi : i ∈ E then (R.marker ⟨i,hi⟩).val else C.size

@[simp] lemma filteredGate_in (R : Readers C E) (i) (hi : i ∈ E) :
    filteredGate R i = (R.marker ⟨i,hi⟩).val := dite_eq_left hi

def defaultBit (R : Readers C E) (i : Fin n) : Bool :=
  if hi : i ∈ E then blocking (C.program.lines (R.marker ⟨i,hi⟩)).op else false

lemma fixed_value (R : Readers C E) (i : ↥E) (x : BitString n)
    (hb : Binary (C.program.lines (R.marker i)).op) (he : x i.val = defaultBit R i.val) :
    traceAt C x (.gate (R.marker i)) = x i.val := by
  rw [defaultBit,dite_eq_left i.property] at he
  rw [he,traceAt,C.program.trace_gate]
  apply blocks hb (R.slot i).2
  change traceAt C x (C.slotWire (R.slot i)) = _
  rw [R.source]
  exact he

lemma delayed (R : Readers C E) (hL : L ⊆ E) {x y : BitString n}
    (hv : Varies x y L) (g : Fin C.size) (ht : ∀ i ∈ L, g.val < filteredGate R i) :
    traceAt C x (.gate g) = traceAt C y (.gate g) := by
  by_contra h
  obtain ⟨a,ha⟩ := Masking.Anchors.changed_slot h
  cases he : (C.program.lines g).wires a with
  | input i =>
    rw [he] at ha
    have hi : i ∈ L := by_contra fun hn => ha (hv i hn)
    have hg := ht _ hi
    rw [filteredGate_in R i (hL hi),← R.eq_marker _ g a he] at hg
    exact hg.false
  | gate p =>
    rw [he] at ha
    have hpg := C.program.lt_of_lines_wires_eq_gate g a p he
    exact ha (delayed R hL hv p (fun i hi => lt_trans (show p.val < g.val from hpg) (ht i hi)))
termination_by g.val
decreasing_by exact hpg

lemma marker_flip {f : BooleanFunction n} (hc : C.Computes interpretation (single f))
    (R : Readers C E) (i : ↥E) (ho : Wire.input i.val ≠ C.outputs 0)
    {x y : BitString n} (hv : Varies x y {i.val}) (hf : f x ≠ f y) :
    traceAt C x (.gate (R.marker i)) ≠ traceAt C y (.gate (R.marker i)) := by
  intro he
  have ht : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine unchanged_outside (U:={.input i.val}) (w:=.input i.val) (Set.mem_singleton _)
      (fun _ h => Or.inl h) (fun p h => hv p (by simpa using h)) ?_ _ (by simpa using ho.symm)
    intro p hp
    rw [show p.1 = R.marker i from R.sole i p hp]
    exact he
  rw [hc,hc,single_apply,single_apply] at ht
  exact hf ht

variable {G : Circuit signature (m*m) 1} {S U A : Finset (Fin (m*m))}

theorem transmits (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (R : Readers G S) (i : ↥S) (ho : Wire.input i.val ≠ G.outputs 0)
    (hb : Binary (G.program.lines (R.marker i)).op) (hA : A ⊆ S)
    (ht : ∀ j ∈ A, filteredGate R i.val < filteredGate R j)
    (x : BitString (m*m)) (hx : x i.val = defaultBit R i.val ∨ Pivotal A x i.val) :
    traceAt G x (.gate (R.marker i)) = x i.val := by
  rcases hx with hx | ⟨y,z,hxy,hyz,hf⟩
  · exact fixed_value R i x hb hx
  have hne := marker_flip hc R i ho hyz hf
  have hi : i.val ∉ A := fun h => (ht _ h).false
  have he := delayed R hA hxy (R.marker i) (by simpa using ht)
  rw [he,hxy i.val hi]
  by_cases h : y i.val = defaultBit R i.val
  · exact fixed_value R i y hb h
  have hz : z i.val ≠ y i.val := by
    intro hn
    have hy : y = z := funext fun j => by
      by_cases hj : j = i.val
      · subst j;exact hn.symm
      exact hyz _ (by simpa using hj)
    exact hf (congrArg _ hy)
  have ht' : z i.val = defaultBit R i.val := by
    cases hh : y i.val <;> cases he' : z i.val <;> cases hd : defaultBit R i.val <;> grind
  rw [fixed_value R i z hb ht'] at hne
  cases hh : y i.val <;> cases he' : z i.val <;>
    cases hd : traceAt G y (.gate (R.marker i)) <;> grind

end QGCT.Quantum.Bridge
