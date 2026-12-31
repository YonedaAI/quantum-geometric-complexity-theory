module

public import QGCT.Quantum.SatReuseProjection

/-!
# Physical incidence and truth tables survive public rewiring
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n k m : ℕ} {C : Circuit signature n 1}

variable {L : ℕ} {e : BitString n → BitString L}
    {P : Program signature n k} {i : Fin k} {w : Wire n k}

lemma widen (a : Fin n → Fin L) (l : Line signature n k) :
    (l.mapInputs a).mapWires Wire.Renaming.castSucc =
      (l.mapWires Wire.Renaming.castSucc).mapInputs a := by
  cases l with
  | mk op v =>
    simp only [Line.mapInputs,Line.mapWires]
    congr 1
    funext i
    simp only [Function.comp_apply,Wire.Renaming.castSucc_apply]
    cases v i <;> rfl

lemma mapped (P : Program signature n k) (a : Fin n → Fin L) (i : Fin k) :
    (P.mapInputs a).lines i = (P.lines i).mapInputs a := by
  induction P with
  | empty => exact Fin.elim0 i
  | gate P l ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Program.mapInputs_gate,Program.lines_gate_last,Program.lines_gate_last,widen]
    rw [Program.mapInputs_gate,Program.lines_gate_castSucc,Program.lines_gate_castSucc,ih,widen]

lemma Reads.mapped (hi : Reads P i w) (a : Fin n → Fin L) :
    Reads (P.mapInputs a) i (w.mapInputs a) := by
  obtain ⟨u,hu⟩ := hi
  rw [Reads,SatReuse.mapped]
  exact ⟨u,congrArg (Wire.mapInputs a) hu⟩

lemma Twice.mapped (h : Twice P w) (a : Fin n → Fin L) :
    Twice (P.mapInputs a) (w.mapInputs a) := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  exact ⟨i,j,hij,hi.mapped _,hj.mapped _⟩

lemma Live.mapped (h : Live P w) (a : Fin n → Fin L) :
    Live (P.mapInputs a) (w.mapInputs a) := by
  intro g
  rcases h g with hg|⟨i,hi⟩
  · exact Or.inl (congrArg (Wire.mapInputs a) hg)
  exact Or.inr ⟨i,hi.mapped _⟩

lemma mapped_cost (a : Fin n → Fin L) (P : Program signature n k) :
    (P.mapInputs a).cost binaryCost = P.cost binaryCost := by
  induction P with
  | empty => rfl
  | gate P l ih =>
    rw [Program.mapInputs_gate,Program.cost_gate,Program.cost_gate,ih,Line.mapInputs_op]

variable {a : Fin n → Fin L}

lemma mapped_observe (ha : ∀ x, e x ∘ a = x) (C : Circuit signature n 1) (i : Fin C.size) :
    observe (C.mapInputs a) e (.gate i) = observe C id (.gate i) := by
  funext x
  change (C.program.mapInputs a).eval interpretation (e x) i = C.program.eval interpretation x i
  rw [Program.eval_mapInputs,ha x]

lemma mapped_chain {a : Fin (k+1) → Fin L} {e : BitString (k+1) → BitString L}
    (ha : ∀ x, e x ∘ a = x) :
    response ((chain k).mapInputs a) e = parity (k+1) := by
  funext x
  rw [response,Circuit.eval_mapInputs,ha x,chain_computes]
  rfl


end QGCT.Quantum.SatReuse
