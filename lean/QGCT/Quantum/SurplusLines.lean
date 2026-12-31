module

public import QGCT.Quantum.BridgeSingle

/-!
# Line replacement at fixed circuit size

Among circuits of a fixed size and output wire, select one minimizing
the sum of source ranks plus one per incoming slot. Even a gate that
could be replaced by a constant without affecting the output is
excluded if it has at least one incoming slot.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n s : ℕ} {C : Circuit signature n 1}

def Legal (L : Fin s → Line signature n s) :=
  ∀ g a, ((L g).wires a).rank ≤ g.val

lemma legal (C : Circuit signature n 1) : Legal C.program.lines :=
  fun g a => Nat.lt_succ_iff.mp (C.rank_lt_of_slotWire_eq (s:=⟨g,a⟩) rfl)

private lemma restrict_wire (w : Wire n (s+1)) (h : w.rank ≤ s) :
    ∃ u : Wire n s, Wire.Renaming.castSucc u = w ∧ u.rank = w.rank := by
  cases w with
  | input i => exact ⟨.input i,rfl,rfl⟩
  | gate j => exact ⟨.gate ⟨j.val,h⟩,rfl,rfl⟩

private lemma restrict_line (L : Line signature n (s+1)) (k : ℕ)
    (hk : k ≤ s) (h : ∀ a, (L.wires a).rank ≤ k) :
    ∃ R : Line signature n s, R.mapWires Wire.Renaming.castSucc = L ∧
      ∀ a, (R.wires a).rank ≤ k := by
  choose u hu he using fun a => restrict_wire (L.wires a) ((h a).trans hk)
  exact ⟨⟨L.op,u⟩,Line.ext rfl (funext hu),fun a => (he a).le.trans (h a)⟩

theorem program_of_lines (L : Fin s → Line signature n s) (h : Legal L) :
    ∃ P : Program signature n s, ∀ g, P.lines g = L g := by
  induction s with
  | zero => exact ⟨.empty,fun g => g.elim0⟩
  | succ s ih =>
    choose R hr hk using fun g => restrict_line (L g) g.val
      (Nat.le_of_lt_succ g.isLt) (h g)
    obtain ⟨P,hP⟩ := ih (fun g => R g.castSucc) (fun g => hk g.castSucc)
    refine ⟨P.gate (R (Fin.last s)),?_⟩
    intro g
    refine Fin.lastCases ?_ (fun j => ?_) g
    · rw [Program.lines_gate_last,hr]
    rw [Program.lines_gate_castSucc,hP,hr]

def price (L : Line signature n s) : ℕ :=
  signature.Arity L.op + ∑ a, (L.wires a).rank

def expense (P : Program signature n s) : ℕ := ∑ g, price (P.lines g)

def Normal (C : Circuit signature n 1) :=
  ∀ P : Program signature n C.size,
    (∀ x, P.trace interpretation x (C.outputs 0) = traceAt C x (C.outputs 0)) →
    expense C.program ≤ expense P

theorem normal_exists (G : Circuit signature n 1) {f : BooleanFunction n}
    (hc : G.Computes interpretation (single f)) :
    ∃ C : Circuit signature n 1, C.size = G.size ∧
      C.Computes interpretation (single f) ∧ Normal C := by
  classical
  let A := fun k => ∃ P : Program signature n G.size, expense P = k ∧
    ∀ x, P.trace interpretation x (G.outputs 0) = f x
  have ha : ∃ k, A k := ⟨_,G.program,rfl,fun x => congrFun (hc x) 0⟩
  obtain ⟨P,hp,he⟩ := Nat.find_spec ha
  refine ⟨⟨P,G.outputs⟩,rfl,?_,?_⟩
  · intro x
    funext i
    rw [Subsingleton.elim i 0]
    exact he x
  intro Q hQ
  change expense P ≤ _
  rw [hp]
  exact Nat.find_min' ha ⟨Q,rfl,fun x => (hQ x).trans (he x)⟩

def read (L : Line signature n s) (v : Wire n s → Bool) : Bool :=
  interpretation L.op (v ∘ L.wires)

lemma trace_gate (C : Circuit signature n 1) (x : BitString n) (g : Fin C.size) :
    traceAt C x (.gate g) = read (C.program.lines g) (traceAt C x) :=
  C.program.trace_gate _ _ g

lemma Normal.rewrite (hn : Normal C) (L : Fin C.size → Line signature n C.size)
    (hl : Legal L) (h : ∀ x, ∀ v : Wire n C.size → Bool,
      (∀ i, v (.input i) = x i) → (∀ g, v (.gate g) = read (L g) v) →
      v (C.outputs 0) = traceAt C x (C.outputs 0)) :
    expense C.program ≤ ∑ g, price (L g) := by
  obtain ⟨P,hP⟩ := program_of_lines L hl
  have e : expense P = ∑ g, price (L g) := by simp [expense,hP]
  rw [← e]
  apply hn P
  intro x
  apply h x _ (fun _ => rfl)
  intro g
  rw [← hP]
  exact P.trace_gate _ _ g

end QGCT.Quantum.Surplus
