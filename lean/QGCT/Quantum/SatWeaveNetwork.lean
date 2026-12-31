module

public import QGCT.Quantum.SatWeaveFuse

/-!
# Applying the local rule to any actual shared Boolean circuit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

open QGCT.Quantum.Unbranched

structure Network (Ω : Type) (L : ℕ) where
  C : Circuit signature L 1
  e : Ω → BitString L
  μ : Gauge Ω
  s : ℕ
  pos : 1 ≤ s
  input : ∀ i, μ.price (fun x => e x i) ≤ 1

namespace Network

variable (T : Network Ω L)

def probe (w : Pins T.C) : Signal Ω :=
  fun x => T.C.program.trace interpretation (T.e x) w

abbrev Arg (g : Fin T.C.size) := Fin (signature.Arity (T.C.program.lines g).op)
abbrev source (g : Fin T.C.size) (i : T.Arg g) := (T.C.program.lines g).wires i

lemma probe_gate (g : Fin T.C.size) :
    T.probe (.gate g) = applyOp (T.C.program.lines g).op (fun i => T.probe (T.source g i)) :=
  funext fun x => T.C.program.trace_gate interpretation (T.e x) g

lemma probe_input (i : Fin L) : T.μ.price (T.probe (.input i)) ≤ 1 := T.input i

def phase : (w : Pins T.C) → Context T.μ T.s (T.probe w)
  | .input i => Context.free ((T.probe_input i).trans T.pos)
  | .gate g => (Classical.choice (exists_step
      (fun i => phase (T.source g i)) (T.probe_gate g))).out
termination_by w => w.rank
decreasing_by exact T.C.program.rank_lt_of_lines_eq g rfl i

def stepAt (g : Fin T.C.size) :
    Step (fun i => T.phase (T.source g i)) (T.probe (.gate g)) :=
  Classical.choice (exists_step (fun i => T.phase (T.source g i)) (T.probe_gate g))

lemma phase_gate (g : Fin T.C.size) :
    T.phase (.gate g) = (T.stepAt g).out := by rw [phase];rfl

def fee (w : Pins T.C) := (T.phase w).value

lemma fee_input (i : Fin L) : T.fee (.input i) ≤ 5 := by
  rw [fee,phase,Context.free_value]
  have := T.probe_input i
  omega

def clip (g : Fin T.C.size) := min T.s (T.μ.price (T.probe (.gate g)))

lemma fee_gate (g : Fin T.C.size) : T.fee (.gate g) ≤ 18 * T.clip g := by
  rw [fee,phase_gate]
  exact Context.clipped _ (T.stepAt g).exactCost

def released (g : Fin T.C.size) := (T.stepAt g).fresh

lemma balance (g : Fin T.C.size) :
    T.s * (T.released g).card + T.fee (.gate g) ≤ ∑ i, T.fee (T.source g i) := by
  rw [fee,phase_gate]
  exact (T.stepAt g).balance

def emitted := univ.biUnion T.released

def atoms := T.emitted ∪ univ.image (T.phase (T.C.outputs 0)).side

lemma atoms_small (g) (hg : g ∈ T.atoms) : T.μ.price g ≤ 2*T.s := by
  rcases mem_union.mp hg with ht|ht
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact (T.stepAt i).tiny g hi
  obtain ⟨q,_,rfl⟩ := mem_image.mp ht
  exact ((T.phase _).small q).trans ((T.phase _).bound.trans (by omega))

lemma atoms_card : T.atoms.card ≤ (∑ i, (T.released i).card) + 2 := by
  exact (card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le (card_image_le.trans (by simp)))

lemma knows_control (w : Pins T.C) : Knows T.atoms (T.phase w).control := by
  induction w using T.C.program.wire_induction with
  | input i =>
    rw [phase]
    exact fun _ _ _ => rfl
  | gate g ih =>
    rw [phase_gate]
    intro x y h
    refine (T.stepAt g).propagate x y (fun w hw => h w ?_) (fun i => ih i x y h)
    exact mem_union_left _ (mem_biUnion.mpr ⟨g,mem_univ _,hw⟩)

lemma knows_output : Knows T.atoms (T.probe (T.C.outputs 0)) := by
  intro x y h
  refine (T.phase _).from_control (T.knows_control _ x y h) ?_
  exact fun i => h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

end Network

end QGCT.Quantum.SatWeave
