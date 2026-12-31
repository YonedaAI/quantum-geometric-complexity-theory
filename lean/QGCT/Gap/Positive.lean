module

public import QGCT.Gap.Strip

/-!
# Programs containing only binary gates

If the total gate count equals the binary gate count, the resulting
presentation uses just AND and OR. Repeated values, including a gate
using the same operand twice, do not require new vertices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {S T : Pool 7} {k : ℕ} {x y z : Bit}

def Positive (S : Pool 7) (k : ℕ) : Prop :=
  ∃ P : Net I₇ positiveGate, (∀ v ∈ S, v ∈ P.all) ∧ P.gates.card ≤ k

theorem Positive.shrink (h : Positive T k) (hs : S ⊆ T) : Positive S k := by
  obtain ⟨P,hp,hl⟩ := h
  exact ⟨P,fun _ hv => hp _ (hs hv),hl⟩

theorem Positive.binary (h : Positive S k) (hx : x ∈ S) (hy : y ∈ S)
    (hz : positiveGate z x y) : Positive (insert z S) (k+1) := by
  obtain ⟨P,hp,hl⟩ := h
  by_cases he : z ∈ P.all
  · exact ⟨P,fun v hv => (Set.mem_insert_iff.mp hv).elim (fun eq => eq.symm ▸ he) (hp v),
      by omega⟩
  have hn : x ≠ y := by
    intro eq
    subst y
    have hz' : z = x := by
      rcases hz with rfl | rfl <;> funext s <;> simp [meetBit,joinBit]
    exact he (hz'.symm ▸ hp x hx)
  obtain ⟨Q,hq,hc⟩ := P.add_node (hp x hx) (hp y hy) hn he hz
  refine ⟨Q, fun v hv => ?_, by omega⟩
  rw [hq]
  exact mem_insert.mpr ((Set.mem_insert_iff.mp hv).imp_right (hp v))

theorem Positive.gate (h : Positive S k) (o : Op) (ho : binaryCost o = 1)
    (v : Fin (signature.Arity o) → Bit) (hv : ∀ i, v i ∈ S) :
    Positive (insert (applyGate o v) S) (k+1) := by
  cases o with
  | and => exact h.binary (hv 0) (hv 1) (Or.inl rfl)
  | or => exact h.binary (hv 0) (hv 1) (Or.inr rfl)
  | const _ | not => simp [binaryCost] at ho

theorem positive_program (p : Program signature 7 k) (hp : binaryCount p = k) :
    Positive (available interpretation p) k := by
  induction p with
  | empty =>
    refine ⟨Net.empty _ _, ?_, le_rfl⟩
    rintro _ ⟨w,rfl⟩
    cases w with
    | input i => exact Net.inp _ ((mem_seven _).mpr ⟨i,rfl⟩)
    | gate i => exact Fin.elim0 i
  | gate p l ih =>
    have hl : binaryCost l.op ≤ 1 := by cases l.op <;> simp [binaryCost]
    have hc := binary_le p
    rw [binaryCount] at hp
    exact ((ih (by omega)).gate l.op (by omega) _ (fun i => ⟨l.wires i,rfl⟩)).shrink
      (available_step p l)

end QGCT.Gap
