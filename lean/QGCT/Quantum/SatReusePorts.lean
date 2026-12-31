module

public import QGCT.Quantum.SatConditionalTop
public import CslibFrontier.Computability.Circuit.Boolean.GateElimination

/-!
# Two distinct consumers in the concrete Boolean circuit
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

variable {P : Program signature n k} {w : Wire n k} {i : Fin k}

def Reads (P : Program signature n k) (i : Fin k) (w : Wire n k) :=
  ∃ a, (P.lines i).wires a = w

def Twice (P : Program signature n k) (w : Wire n k) :=
  ∃ i j, i ≠ j ∧ Reads P i w ∧ Reads P j w

def Live (P : Program signature n k) (w : Wire n k) :=
  ∀ g : Fin k, w = .gate g ∨ ∃ i, Reads P i (.gate g)

lemma Reads.extend (h : Reads P i w) (l : Line signature n k) :
    Reads (P.gate l) i.castSucc w.castSucc := by
  obtain ⟨a,ha⟩ := h
  rw [Reads,Program.lines_gate_castSucc]
  exact ⟨a,congrArg Wire.castSucc ha⟩

lemma Twice.extend (h : Twice P w) (l : Line signature n k) :
    Twice (P.gate l) w.castSucc := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  exact ⟨i.castSucc,j.castSucc,fun eq => hij (Fin.castSucc_injective k eq),hi.extend _,hj.extend _⟩

lemma read_last (P : Program signature n k) (l : Line signature n k)
    (a : Fin (signature.Arity l.op)) :
    Reads (P.gate l) (Fin.last k) (l.wires a).castSucc := by
  rw [Reads,Program.lines_gate_last]
  exact ⟨a,rfl⟩

lemma twice_xor (P : Program signature n k) (u v : Wire n k) :
    Twice (P.appendXor u v) u.castSucc.castSucc.castSucc.castSucc := by
  unfold Program.appendXor
  apply Twice.extend
  apply Twice.extend
  refine ⟨(Fin.last k).castSucc,Fin.last _,Fin.castSucc_ne_last _,?_,?_⟩
  · apply Reads.extend
    exact read_last P ⟨.or,![u,v]⟩ 0
  exact read_last _ ⟨.and,![u.castSucc,v.castSucc]⟩ 0

lemma Twice.shared {g : Fin C.size} (h : Twice C.program (.gate g)) : g ∈ shared C := by
  obtain ⟨i,j,hij,⟨a,ha⟩,⟨b,hb⟩⟩ := h
  let p : C.Slot := ⟨i,a⟩
  let q : C.Slot := ⟨j,b⟩
  have hp : C.slotWire p = .gate g := ha
  have hq : C.slotWire q = .gate g := hb
  have hz : C.outDeg (.gate g) ≠ 0 := fun he => C.outDeg_eq_zero_iff.mp he p hp
  have ho : uses C (.gate g) ≠ 1 := fun he =>
    hij (congrArg Sigma.fst ((one_use hp he).2 q hq).symm)
  apply (mem_shared _).mpr
  unfold uses at *
  omega

lemma Live.no_dead (h : Live C.program (C.outputs 0)) : C.NoDeadGates := by
  intro g hg
  rcases h g with he|⟨i,a,ha⟩
  · exact C.mem_outputsFinset.mpr ⟨0,he⟩
  exact (C.outDeg_eq_zero_iff.mp hg ⟨i,a⟩ ha).elim


lemma Live.append {u : Wire n k} (h : Live P u) (v : Wire n k) :
    Live (P.appendXor u v) (.gate (Fin.last _)) := by
  let l₀ : Line signature n k := ⟨.or,![u,v]⟩
  let l₁ : Line signature n (k+1) := ⟨.and,![u.castSucc,v.castSucc]⟩
  let l₂ : Line signature n (k+2) := ⟨.not,![Wire.gate (Fin.last (k+1))]⟩
  let l₃ : Line signature n (k+3) :=
    ⟨.and,![Wire.gate (Fin.last k).castSucc.castSucc, Wire.gate (Fin.last (k+2))]⟩
  let Q := ((P.gate l₀).gate l₁).gate l₂
  intro g
  refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ?_) g
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact ⟨_,read_last Q l₃ 1⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact ⟨_,(read_last _ l₂ 0).extend l₃⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact ⟨_,read_last Q l₃ 0⟩
  rcases h i with he|⟨j,hj⟩
  · subst u
    exact ⟨_,(((read_last P l₀ 0).extend l₁).extend l₂).extend l₃⟩
  exact ⟨_,(((hj.extend l₀).extend l₁).extend l₂).extend l₃⟩

end QGCT.Quantum.SatReuse
