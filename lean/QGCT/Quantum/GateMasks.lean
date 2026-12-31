module

public import QGCT.Quantum.GateBranches

/-!
# Small sets of controls

A uniform setting of a small number of input bits can force a wire to
either Boolean value. Recording where those inputs are read ensures
that none can coincide with a single-use input first read later.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Unbranched

variable {n k r : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}
  {w : Wire n C.size}

/-- A uniform control on at most k inputs, all read at rank at most r. -/
def Controls (C : Circuit signature n 1) (w : Wire n C.size) (k r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), R.card ≤ k ∧
    (∀ i ∈ R, ∃ p : C.Slot, C.slotWire p = .input i ∧ (Wire.gate p.1 : Wire n C.size).rank ≤ r) ∧
    ∀ (c : Bool) (x : BitString n), (∀ i ∈ R, x i = c) → C.program.trace interpretation x w = c

def Easy (C : Circuit signature n 1) (w : Wire n C.size) (k : ℕ) : Prop :=
  Controls C w k w.rank

lemma Controls.mono (hw : Controls C w k r) {k' r' : ℕ} (hk : k ≤ k') (hr : r ≤ r') :
    Controls C w k' r' := by
  obtain ⟨R, hR, h, hh⟩ := hw
  refine ⟨R, hR.trans hk, ?_, hh⟩
  intro i hi
  obtain ⟨p, hp, hp'⟩ := h i hi
  exact ⟨p, hp, hp'.trans hr⟩

lemma raw_control {g : Fin C.size} {a : Fin (signature.Arity (C.program.lines g).op)}
    {i : Fin n} (ha : (C.program.lines g).wires a = .input i) :
    Controls C ((C.program.lines g).wires a) 1 (Wire.gate g : Wire n C.size).rank := by
  refine ⟨{i}, by simp, ?_, ?_⟩
  · intro j hj
    rw [mem_singleton.mp hj]
    exact ⟨⟨g, a⟩, ha, le_rfl⟩
  · intro c x hx
    rw [ha]
    exact hx i (mem_singleton_self _)

lemma binary_idempotent (op : Op) (a b : Fin (signature.Arity op)) (hab : a ≠ b) (c : Bool) :
    interpretation op (fun _ => c) = c := by
  cases op with
  | const z => exact a.elim0
  | not => exact (hab (Subsingleton.elim a b)).elim
  | and | or => cases c <;> rfl

lemma control_pair {g : Fin C.size} (a b : Fin (signature.Arity (C.program.lines g).op))
    (hab : a ≠ b) {l : ℕ}
    (ha : Controls C ((C.program.lines g).wires a) k (Wire.gate g : Wire n C.size).rank)
    (hb : Controls C ((C.program.lines g).wires b) l (Wire.gate g : Wire n C.size).rank) :
    Easy C (.gate g) (k + l) := by
  obtain ⟨R, hR, hr, h⟩ := ha
  obtain ⟨S, hS, hs, h'⟩ := hb
  refine ⟨R ∪ S, (card_union_le R S).trans (Nat.add_le_add hR hS), ?_, ?_⟩
  · intro i hi
    exact (mem_union.mp hi).elim (hr _ ·) (hs _ ·)
  intro c x hx
  rw [C.program.trace_gate]
  refine Eq.trans ?_ (binary_idempotent _ a b hab c)
  apply congrArg
  funext d
  rcases exhaust_pair a b hab d with rfl | rfl
  · exact h c x (fun i hi => hx i (mem_union_left _ hi))
  · exact h' c x (fun i hi => hx i (mem_union_right _ hi))

lemma easy_pair {g : Fin C.size} (a b : Fin (signature.Arity (C.program.lines g).op))
    (hab : a ≠ b) {i j : Fin n} (ha : (C.program.lines g).wires a = .input i)
    (hb : (C.program.lines g).wires b = .input j) : Easy C (.gate g) 2 :=
  control_pair a b hab (raw_control ha) (raw_control hb)

lemma easy_step {g : Fin C.size} (a b : Fin (signature.Arity (C.program.lines g).op))
    (hab : a ≠ b) {i : Fin n} (ha : (C.program.lines g).wires a = .input i)
    (hb : Easy C ((C.program.lines g).wires b) 2) : Easy C (.gate g) 3 :=
  control_pair a b hab (raw_control ha) (Controls.mono hb le_rfl
    (C.rank_lt_of_slotWire_eq (s := ⟨g, b⟩) rfl).le)

/-- A short control acting on the other argument could mask all dependence
on a single-use input. This contradicts resilience to that many fixes. -/
theorem no_easy_neighbor (hc : C.Computes interpretation (single f)) (hf : Resilient f E k)
    (g : Fin C.size) (a b : Fin (signature.Arity (C.program.lines g).op)) (hab : a ≠ b)
    {i : Fin n} (hi : i ∈ E) (ha : (C.program.lines g).wires a = .input i)
    (hu : uses C (.input i) = 1) (hb : Easy C ((C.program.lines g).wires b) k) : False := by
  obtain ⟨R, hR, hr, h⟩ := hb
  obtain ⟨ho, hp⟩ := one_use (p := ⟨g, a⟩) ha hu
  have hnot : i ∉ R := by
    intro hmem
    obtain ⟨p, hpi, hpr⟩ := hr _ hmem
    rw [hp p hpi] at hpr
    exact (C.rank_lt_of_slotWire_eq (s := ⟨g, b⟩) rfl).not_ge hpr
  obtain ⟨c, hctrl⟩ := controlling _ a b hab
  obtain ⟨x, y, hx, hxy, hne⟩ := hf i hi R hnot hR (fun _ => c)
  have hy : ∀ j ∈ R, y j = c := fun j hj =>
    (hxy j (fun he => hnot (he ▸ hj))).symm.trans (hx _ hj)
  have heval : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    apply unchanged_outside (U := {.input i}) (w := .input i) (Set.mem_singleton _)
      (fun _ hp => Or.inl hp) hxy _ (C.outputs 0) (fun h => ho (Eq.symm h))
    intro p hp'
    rw [hp p hp']
    change C.program.trace interpretation x (.gate g) = C.program.trace interpretation y (.gate g)
    rw [C.program.trace_gate, C.program.trace_gate]
    exact hctrl _ _ (h c x hx) (h c y hy)
  rw [hc, hc, single_apply, single_apply] at heval
  exact hne heval

end QGCT.Quantum.Unbranched
