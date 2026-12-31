module

public import QGCT.Gap.Normalized

/-!
# Restricting an arbitrary shared program

A normalized support uses at most one new signed gate per original
binary operation. It saves at least one binary operation as soon as a
wire mixes the suppressed variable with the other variables. This
argument allows unused gates, repeated operands and arbitrary fanout.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

def binaryCost : Op → ℕ
  | .and | .or => 1
  | .not | .const _ => 0

def binaryCount {k : ℕ} : Program signature 7 k → ℕ
  | .empty => 0
  | .gate p l => binaryCount p + binaryCost l.op

theorem binary_le {k : ℕ} (p : Program signature 7 k) : binaryCount p ≤ k := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    rw [binaryCount]
    exact Nat.add_le_add ih (by cases l.op <;> simp [binaryCost])

def Seen (P : Net I₆ signed) (v : Bit) := normal v = zeroBit ∨ normal v ∈ P.all

def Strip (S : Pool 7) (c : ℕ) : Prop :=
  ∃ P : Net I₆ signed, (∀ v ∈ S, Seen P v) ∧ P.gates.card ≤ c ∧
    (∀ v ∈ S, Mixed v → P.gates.card < c)

variable {S T : Pool 7} {c k : ℕ} {x y z : Bit}

theorem Strip.shrink (h : Strip T c) (hs : S ⊆ T) : Strip S c := by
  obtain ⟨P,hp,hl,hm⟩ := h
  exact ⟨P, fun _ hv => hp _ (hs hv), hl, fun _ hv => hm _ (hs hv)⟩

theorem Strip.binary (h : Strip S c) (hx : x ∈ S) (hy : y ∈ S) (hz : positiveGate z x y) :
    Strip (insert z S) (c+1) := by
  obtain ⟨P,hp,hl,hm⟩ := h
  by_cases he : Seen P z
  · refine ⟨P, fun v hv => ?_, by omega, fun _ _ _ => by omega⟩
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact he
    · exact hp v hv
  have hn : normal z ∉ P.all := fun ht => he (Or.inr ht)
  have ht (v) (hv : v ∈ S) : normal z ≠ normal v := by
    intro hu
    exact he (by unfold Seen; rw [hu]; exact hp v hv)
  obtain ⟨hnx,hny,hxy⟩ := normal_new hz (fun hu => he (Or.inl hu)) (ht _ hx) (ht _ hy)
  obtain ⟨Q,hq,hc⟩ := P.add_node ((hp x hx).resolve_left hnx) ((hp y hy).resolve_left hny)
    hxy hn (normal_signed hz)
  refine ⟨Q, fun v hv => ?_, by omega, fun v hv hu => ?_⟩
  · unfold Seen
    rw [hq]
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact Or.inr (mem_insert_self _ _)
    · exact (hp v hv).imp_right mem_insert_of_mem
  · have hu' : P.gates.card < c := by
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact (mixed_parent hz hu hnx hny).elim (hm x hx) (hm y hy)
      · exact hm _ hv hu
    omega

theorem Strip.gate (h : Strip S c) (o : Op) (v : Fin (signature.Arity o) → Bit)
    (hv : ∀ i, v i ∈ S) :
    Strip (insert (applyGate o v) S) (c + binaryCost o) := by
  cases o with
  | and => exact h.binary (hv 0) (hv 1) (Or.inl rfl)
  | or => exact h.binary (hv 0) (hv 1) (Or.inr rfl)
  | const b =>
    obtain ⟨P,hp,hl,hm⟩ := h
    refine ⟨P,fun u hu => ?_,hl,fun u hu he => ?_⟩
    · rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact Or.inl (normal_const b)
      · exact hp _ hu
    · rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact (he.1 (normal_const b)).elim
      · exact hm _ hu he
  | not =>
    obtain ⟨P,hp,hl,hm⟩ := h
    refine ⟨P,fun u hu => ?_,hl,fun u hu he => ?_⟩
    · rcases Set.mem_insert_iff.mp hu with rfl | hu
      · change Seen P (fun s => !(v 0 s))
        unfold Seen
        rw [normal_not]
        exact hp _ (hv 0)
      · exact hp _ hu
    · rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact hm _ (hv 0) (mixed_not _ he)
      · exact hm _ hu he

theorem available_step (p : Program signature 7 k) (l : Line signature 7 k) :
    available interpretation (p.gate l) ⊆
      insert (applyGate l.op (fun i => p.wireFunction interpretation (l.wires i)))
        (available interpretation p) := by
  rintro _ ⟨w,rfl⟩
  cases w with
  | input i => exact Set.mem_insert_of_mem _ ⟨.input i,rfl⟩
  | gate i =>
    induction i using Fin.lastCases with
    | last =>
      apply Set.mem_insert_iff.mpr
      left
      rw [Program.wireFunction_gate, Program.gateFunction_gate_last]
      rfl
    | cast j =>
      exact Set.mem_insert_of_mem _ ⟨.gate j, by rw [Program.wireFunction_gate,
        Program.wireFunction_gate, Program.gateFunction_gate_castSucc]⟩

theorem strip_program (p : Program signature 7 k) :
    Strip (available interpretation p) (binaryCount p) := by
  induction p with
  | empty =>
    refine ⟨Net.empty _ _, ?_, le_rfl, ?_⟩
    · rintro _ ⟨w,rfl⟩
      cases w with
      | input i => exact (normal_input i).imp_right (Net.inp _)
      | gate i => exact Fin.elim0 i
    · rintro _ ⟨w,rfl⟩ h
      cases w with
      | input i => exact (not_mixed_input i h).elim
      | gate i => exact Fin.elim0 i
  | gate p l ih =>
    exact (ih.gate l.op _ (fun i => ⟨l.wires i,rfl⟩)).shrink (available_step p l)

theorem seven_binary (p : Program signature 7 k) (h : seven ∈ available interpretation p) :
    9 ≤ binaryCount p := by
  obtain ⟨P,hp,_,hm⟩ := strip_program p
  have he := (hp seven h).resolve_left seven_mixed.1
  rw [normal_seven] at he
  exact Nat.lt_of_le_of_lt (six_net_lower P he) (hm _ h seven_mixed)

end QGCT.Gap
