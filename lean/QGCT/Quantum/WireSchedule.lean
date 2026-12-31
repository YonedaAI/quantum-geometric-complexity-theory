module

public import QGCT.Quantum.ArcBounds

/-!
# Live wires in any one-pass topological schedule

Input wires appear once, in any order, at distinct times. Gates can run in
parallel but must run strictly after their arguments are produced. A wire is
live at a cut when it has been produced and is still needed by some later
gate or by the final readout. This is a width statement for a schedule with
one production of each wire. It makes no assumption about gate count.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits
open QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {σ : Signature} {n : ℕ}

/-- Gate times need not be distinct, and the input order is arbitrary. -/
structure WireSchedule (C : Circuit σ n 1) where
  time : Wire n C.size → ℕ
  inputs_injective : Function.Injective (fun i => time (.input i))
  reads_after : ∀ k j, time ((C.program.lines k).wires j) < time (.gate k)

namespace WireSchedule

variable {C : Circuit σ n 1}

/-- A schedule always exists. Here the inputs precede the original program. -/
def serial (C : Circuit σ n 1) : WireSchedule C where
  time := Wire.elim Fin.val (fun k => n + k.val)
  inputs_injective := fun _ _ h => Fin.ext h
  reads_after k j := by
    cases h : (C.program.lines k).wires j with
    | input i => exact i.isLt.trans_le (Nat.le_add_right _ _)
    | gate l => exact Nat.add_lt_add_left (C.program.lt_of_lines_wires_eq_gate k j l h) n

def inputsBefore (T : WireSchedule C) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun i => T.time (.input i) < t

def cut (T : WireSchedule C) (t : ℕ) : DAGCut C (T.inputsBefore t) :=
  ⟨fun k => decide (T.time (.gate k) < t)⟩

/-- A distinct live value is counted once, even when several remaining
gates need it. The designated output is retained until the final readout. -/
def live (T : WireSchedule C) (t : ℕ) : Finset (Wire n C.size) :=
  univ.filter fun w => T.time w < t ∧ (w = C.outputs 0 ∨
    ∃ k : Fin C.size, t ≤ T.time (.gate k) ∧ ∃ j, (C.program.lines k).wires j = w)

def lastTime (T : WireSchedule C) : ℕ := univ.sup T.time

def width (T : WireSchedule C) : ℕ :=
  (range (T.lastTime + 2)).sup (fun t => (T.live t).card)

@[simp] lemma mem_inputsBefore (T : WireSchedule C) (t : ℕ) (i : Fin n) :
    i ∈ T.inputsBefore t ↔ T.time (.input i) < t := by simp [inputsBefore]

lemma cut_owner (T : WireSchedule C) (t : ℕ) (w : Wire n C.size) :
    (T.cut t).owner w = decide (T.time w < t) := by
  cases w <;> simp [cut, DAGCut.owner]

theorem no_feedback (T : WireSchedule C) (t : ℕ) : (T.cut t).ports false = ∅ := by
  apply eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨ho, hc⟩ := (mem_filter.mp hw).2
  rw [cut_owner] at ho
  rcases hc with ⟨h, _⟩ | ⟨k, hk, j, rfl⟩
  · contradiction
  · simp only [cut, ne_eq, decide_eq_false_iff_not, not_not] at hk
    exact (of_decide_eq_false ho) ((T.reads_after k j).trans hk)

theorem live_eq_ports (T : WireSchedule C) (t : ℕ) : T.live t = (T.cut t).ports true := by
  ext w
  simp only [live, DAGCut.ports, mem_filter, cut_owner, decide_eq_true_eq, true_and]
  simp [cut]

lemma live_le_width (T : WireSchedule C) {t : ℕ} (ht : t ≤ T.lastTime + 1) :
    (T.live t).card ≤ T.width :=
  le_sup (f := fun t => (T.live t).card) (mem_range.mpr (show t < T.lastTime + 2 by omega))

section Graphs

variable {m : ℕ} {C : Circuit σ (m * m) 1}

private lemma arc_step (T : WireSchedule C) (t : ℕ) :
    (activeArcs (T.inputsBefore (t + 1))).card ≤ (activeArcs (T.inputsBefore t)).card + 1 := by
  let A := activeArcs (T.inputsBefore (t + 1))
  let B := activeArcs (T.inputsBefore t)
  have he (z : Arc m) (hz : z ∈ A \ B) :
      T.time (.input (finProdFinEquiv z)) = t := by
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hz
    obtain ⟨hne, ht⟩ := mem_activeArcs.mp ha
    have hl : ¬ T.time (.input (finProdFinEquiv z)) < t :=
      fun h => hb (mem_activeArcs.mpr ⟨hne, (mem_inputsBefore _ _ _).mpr h⟩)
    rw [mem_inputsBefore] at ht
    omega
  have hs : (A \ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact finProdFinEquiv.injective (T.inputs_injective ((he _ ha).trans (he _ hb).symm))
  exact (card_le_card_sdiff_add_card (s := A) (t := B)).trans (by
    rw [add_comm]; exact Nat.add_le_add_left hs _)

/-- No matter how gates and input reads are interleaved, some time cut
has exactly half of the nondiagonal arcs on each side. -/
theorem exists_balanced_time (T : WireSchedule C) :
    ∃ t ≤ T.lastTime + 1, Balanced (T.inputsBefore t) := by
  let g (t : ℕ) := (activeArcs (T.inputsBefore t)).card
  have h₀ : g 0 = 0 := by simp [g, activeArcs]
  have hall : T.inputsBefore (T.lastTime + 1) = univ := by
    ext i
    simp only [mem_inputsBefore, mem_univ, iff_true, Nat.lt_succ_iff]
    exact le_sup (f := T.time) (mem_univ _)
  have he : g (T.lastTime + 1) = m * (m - 1) := by
    unfold g
    rw [hall]
    have h := ArcCut.active_sum (m := m) univ
    have hz : activeArcs (m := m) ∅ = ∅ := by ext; simp
    simpa [hz] using h
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self m
  have hlast : k ≤ g (T.lastTime + 1) := by omega
  have h : ∃ t, k ≤ g t := ⟨_, hlast⟩
  refine ⟨Nat.find h, Nat.find_min' h hlast, ?_⟩
  change 2 * g (Nat.find h) = m * (m - 1)
  have hle := Nat.find_spec h
  cases ht : Nat.find h with
  | zero => rw [ht] at hle; omega
  | succ t =>
    have hprev : ¬ k ≤ g t := Nat.find_min h (by omega)
    have hstep : g (t + 1) ≤ g t + 1 := T.arc_step t
    rw [ht] at hle
    omega

/-- A linear live-wire lower bound for the entire cycle sandwich, even
with arbitrary Boolean gate types and fanout. -/
theorem cycle_width (T : WireSchedule C) {I : Interpretation σ Bool} {f : BooleanFunction (m * m)}
    (hc : C.Computes I (single f)) (hf : CycleSandwich f) :
    m ≤ T.width + 4 + Nat.clog 2 m / 2 := by
  obtain ⟨t, ht, hb⟩ := T.exists_balanced_time
  have h := (T.cut t).balanced_bandwidth hc hf hb
  rw [DAGCut.bandwidth, T.no_feedback, card_empty, add_zero, ← T.live_eq_ports] at h
  have := T.live_le_width ht
  omega

/-- A quadratic number of values is live at some time in *every* one-pass
schedule for directed Hamiltonian cycle. The input order is unrestricted.
The theorem permits arbitrary Boolean gate types, parallelism and fanout. -/
theorem hamiltonian_width (T : WireSchedule C) {I : Interpretation σ Bool}
    (hc : C.Computes I (single (directedHamiltonian m))) (hm : 32 ≤ m) :
    m ^ 2 ≤ 1600 * T.width := by
  obtain ⟨t, ht, hb⟩ := T.exists_balanced_time
  have h := (T.cut t).hamiltonian_arc_one_way hc hb hm (T.no_feedback t)
  rw [← T.live_eq_ports] at h
  exact h.trans (Nat.mul_le_mul_left _ (T.live_le_width ht))

end Graphs

end WireSchedule

end QGCT.Quantum
