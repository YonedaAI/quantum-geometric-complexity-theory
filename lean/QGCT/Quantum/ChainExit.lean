module

public import QGCT.Quantum.ThreeRows
public import QGCT.Quantum.GateReaders

/-!
# Following two gates from a variable

A chain consists of an input, its only consuming gate, and that gate's
only consumer. A changing wire outside the first two positions has
a changing second gate among its ancestors. Both inputs of a binary gate
may use the same wire.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}

abbrev traceAt (C : Circuit signature n 1) (x : BitString n) (w : Wire n C.size) : Bool :=
  C.program.trace interpretation x w

lemma escape (C : Circuit signature n 1) {x y : BitString n}
    (U : Set (Wire n C.size)) (hu : ∀ i, x i ≠ y i → .input i ∈ U)
    (w : Wire n C.size) (hw : w ∉ U) (h : traceAt C x w ≠ traceAt C y w) :
    ∃ p : C.Slot, C.slotWire p ∈ U ∧ Wire.gate p.1 ∉ U ∧
      (Wire.gate p.1 : Wire n C.size).rank ≤ w.rank ∧
      traceAt C x (.gate p.1) ≠ traceAt C y (.gate p.1) := by
  revert hw h
  induction w using C.program.wire_induction with
  | input i =>
    intro hi h
    exact (hi (hu i h)).elim
  | gate g ih =>
    intro hg h
    have ha : ∃ a, traceAt C x ((C.program.lines g).wires a) ≠
        traceAt C y ((C.program.lines g).wires a) := by
      by_contra! h'
      apply h
      unfold traceAt
      rw [C.program.trace_gate, C.program.trace_gate]
      exact congrArg _ (funext h')
    obtain ⟨a, ha⟩ := ha
    by_cases hmem : (C.program.lines g).wires a ∈ U
    · exact ⟨⟨g,a⟩,hmem,hg,le_rfl,h⟩
    obtain ⟨p,hp,hp',hr,hp''⟩ := ih a hmem ha
    exact ⟨p,hp,hp',hr.trans (C.program.rank_lt_of_lines_eq g rfl a).le,hp''⟩

lemma output_rank (hn : C.NoDeadGates) (g : Fin C.size) :
    (Wire.gate g : Wire n C.size).rank ≤ (C.outputs 0).rank := by
  let l : Fin C.size := ⟨C.size - 1, by have := g.isLt; omega⟩
  have hd : C.outDeg (.gate l) = 0 := by
    apply C.outDeg_eq_zero_iff.mpr
    intro p hp
    have h := C.program.lt_of_lines_wires_eq_gate p.1 p.2 l hp
    change C.size - 1 < p.1.val at h
    omega
  obtain ⟨j, hj⟩ := C.mem_outputsFinset.mp (hn l hd)
  rw [Subsingleton.elim j 0] at hj
  rw [hj]
  simp only [Wire.rank,l]
  omega

structure Chains (C : Circuit signature n 1) (E : Finset (Fin n)) extends Readers C E where
  later : ↥E → C.Slot
  gateSource : ∀ i : ↥E, C.slotWire (later i) = .gate (toReaders.marker i)
  gateSole : ∀ i : ↥E, ∀ p : C.Slot,
    C.slotWire p = .gate (toReaders.marker i) → p.1 = (later i).1

namespace Chains

variable (R : Chains C E)

abbrev first (i : ↥E) := R.toReaders.marker i
abbrev second (i : ↥E) := (R.later i).1

lemma progression (i : ↥E) : R.first i < R.second i :=
  C.program.lt_of_lines_wires_eq_gate _ _ _ (R.gateSource i)

lemma pass (i : ↥E) {x y : BitString n} (hxy : ∀ p, p ≠ i.val → x p = y p)
    (w : Wire n C.size) (hw : w ≠ .input i.val) (hw' : w ≠ .gate (R.first i))
    (h : traceAt C x w ≠ traceAt C y w) :
    (Wire.gate (R.second i) : Wire n C.size).rank ≤ w.rank ∧
      traceAt C x (.gate (R.second i)) ≠ traceAt C y (.gate (R.second i)) := by
  let U : Set (Wire n C.size) := {.input i.val, .gate (R.first i)}
  have hU (j) (hj : x j ≠ y j) : Wire.input j ∈ U :=
    Or.inl (by rw [show j = i.val by by_contra he; exact hj (hxy _ he)])
  obtain ⟨p,hp,hpo,hr,he⟩ := escape C U hU w (by simp [U,hw,hw']) h
  rcases hp with hp | hp
  · exact (hpo (Or.inr (congrArg Wire.gate (R.sole i p hp)))).elim
  · have heq : p.1 = R.second i := R.gateSole i p hp
    rw [heq] at hr he
    exact ⟨hr,he⟩

lemma pass_output (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (i : ↥E) {x y : BitString n} (hxy : ∀ p, p ≠ i.val → x p = y p) (h : f x ≠ f y) :
    traceAt C x (.gate (R.second i)) ≠ traceAt C y (.gate (R.second i)) := by
  have hr := output_rank hn (R.second i)
  have hlt := R.progression i
  have hw : C.outputs 0 ≠ .input i.val := by
    intro hw
    rw [hw] at hr
    simp [Wire.rank] at hr
  have hw' : C.outputs 0 ≠ .gate (R.first i) := by
    intro hw
    rw [hw] at hr
    simp only [Wire.rank] at hr
    omega
  have he : C.eval interpretation x 0 ≠ C.eval interpretation y 0 := by
    rw [hc, hc, single_apply, single_apply]
    exact h
  exact (R.pass i hxy (C.outputs 0) hw hw' he).2

theorem distinct_levels (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (i j : ↥E) : R.second i ≠ R.first j := by
  intro he
  have hne : i.val ≠ j.val := by
    intro h
    have h' : i = j := Subtype.ext h
    subst j
    exact (R.progression i).ne he.symm
  obtain ⟨x,y,hx,hy,hxy,hne'⟩ := hf.fixed i.property hne (R.toReaders.setting j.val)
  have h := R.pass_output hn hc i hxy hne'
  rw [he] at h
  exact h (R.toReaders.masked j x y hx hy)

end Chains
end QGCT.Quantum.Components
