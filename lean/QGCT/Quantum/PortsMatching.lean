module

public import QGCT.Quantum.PortsIndependent

/-!
# The raw-input sharing relation is a matching

A label with two open steps has exactly two readers. If these have
different raw partners, fixing both partners to control the two
operations erases all dependence on the label. Two-pin resilience
excludes this even if the partners lie outside the active set.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Ports

variable {n : ℕ} {C : Circuit signature n 1} {E X : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j l : Fin n} {g h k r s : Fin C.size}

def Shared (C : Circuit signature n 1) (i j : Fin n) :=
  i ≠ j ∧ ∃ g, Reads C i g ∧ Reads C j g

lemma Shared.symm (h : Shared C i j) : Shared C j i := by
  obtain ⟨hne,g,eg,ej⟩ := h
  exact ⟨hne.symm,g,ej,eg⟩

lemma one_neighbor {f : BooleanFunction n} (hc : C.Computes interpretation (single f))
    (hr : Resilient f E 2) (a : Frame A) (hi : Stem A i)
    (hij : Shared C i j) (hil : Shared C i l) : j = l := by
  obtain ⟨ne,g,eg,ej⟩ := hij
  obtain ⟨ne',r,er,el⟩ := hil
  have og := hi.open1 eg
  by_cases h : g = r
  · subst r
    rcases other eg ej (fun he => ne (Wire.input.inj he)) el with he | he
    · exact (ne' (Wire.input.inj he).symm).elim
    exact (Wire.input.inj he).symm
  by_contra hn
  let z (t : Fin n) := if t=j then bit C g else bit C r
  obtain ⟨x,y,hx,hy,hf⟩ := hr i hi.mem {j,l} (by simp [ne,ne']) (by simp [hn]) z
  have fixed (t w) (et : Reads C i t) (ew : Reads C w t) (hw : w ∈ ({j,l} : Finset _))
      (hne : w ≠ i) (hv : z w = bit C t) :
      traceAt C x (.gate t) = traceAt C y (.gate t) := by
    have hb := (hi.open1 et).binary
    have h₁ := (hx _ hw).trans hv
    rw [trace_gate,trace_gate,hb.force ew _ h₁,hb.force ew _ ((hy w hne).symm.trans h₁)]
  have ho : C.outputs 0 ≠ .input i := by
    intro he
    obtain ⟨_,_,hv,_⟩ := a.normal.shift g og.binary.pos false
    have hne := hv.output
    rw [he] at hne
    exact hne (hv.inputs i)
  apply hf
  have ht : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine C.program.wire_induction (P:=fun w => w ≠ .input i →
        traceAt C x w = traceAt C y w)
      (fun t e => hy t (fun h => e (congrArg _ h))) ?_ _ ho
    intro t ih _
    by_cases et : Reads C i t
    · rcases a.seed_double hi eg er h et with rfl | rfl
      · exact fixed _ _ eg ej (by simp) ne.symm (by simp [z])
      exact fixed _ _ er el (by simp) ne'.symm (by simp [z,Ne.symm hn])
    rw [trace_gate,trace_gate]
    unfold Surplus.read
    exact congrArg _ (funext fun d => ih d (fun he =>
      et (mem_image.mpr ⟨d,mem_univ _,he⟩)))
  rwa [hc,hc,single_apply,single_apply] at ht

end QGCT.Quantum.Ports
