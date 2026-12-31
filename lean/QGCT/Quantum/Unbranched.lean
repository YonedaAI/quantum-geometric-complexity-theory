module

public import QGCT.Quantum.ArcResilience
public import CslibFrontier.Computability.Circuit.CriticalPath

/-!
# Unbranched dependence in shared De Morgan circuits

Count the final readout as one use. Follow an essential variable through
wires with just one use. If the function still depends on that variable
after any one other bit is fixed, a binary gate reached this way cannot
read another input directly. An appropriate setting of that input would
force the gate to be constant and prevent any change from getting through.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum

variable {n k : ℕ} {f : BooleanFunction n} {E : Finset (Fin n)}

lemma Resilient.essential (hf : Resilient f E k) {i : Fin n} (hi : i ∈ E) :
    ∃ x y : BitString n, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y := by
  obtain ⟨x, y, _, hxy, he⟩ := hf i hi ∅ (notMem_empty _) (Nat.zero_le k) (fun _ => false)
  exact ⟨x, y, hxy, he⟩

lemma Resilient.fixed (hf : Resilient f E 1) {i j : Fin n} (hi : i ∈ E) (hij : i ≠ j)
    (b : Bool) : ∃ x y : BitString n, x j = b ∧ y j = b ∧
      (∀ r, r ≠ i → x r = y r) ∧ f x ≠ f y := by
  obtain ⟨x, y, h, hxy, he⟩ := hf i hi {j} (by simp [hij]) (by simp) (fun _ => b)
  have hx := h j (mem_singleton_self _)
  exact ⟨x, y, hx, (hxy j hij.symm).symm.trans hx, hxy, he⟩

namespace Unbranched

variable {C : Circuit signature n 1} {w : Wire n C.size}

/-- Number of argument slots and final readouts supplied by a wire. -/
def uses (C : Circuit signature n 1) (w : Wire n C.size) : ℕ :=
  C.outDeg w + if w = C.outputs 0 then 1 else 0

lemma gate_used (hC : C.NoDeadGates) (g : Fin C.size) : 0 < uses C (.gate g) := by
  by_cases h : C.outDeg (.gate g) = 0
  · obtain ⟨o, he⟩ := C.mem_outputsFinset.mp (hC g h)
    rw [Subsingleton.elim o 0] at he
    simp [uses, he.symm]
  · exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_add_right _ _)

lemma input_used (hc : C.Computes interpretation (single f)) (hf : Resilient f E k)
    {i : Fin n} (hi : i ∈ E) : 0 < uses C (.input i) := by
  by_contra! h
  have hd : C.outDeg (.input i) = 0 := by unfold uses at h; omega
  have ho : Wire.input i ∉ C.outputsFinset := by
    intro hm
    obtain ⟨o, he⟩ := C.mem_outputsFinset.mp hm
    rw [Subsingleton.elim o 0] at he
    simp [uses, he.symm] at h
  obtain ⟨x, y, hxy, he⟩ := hf.essential hi
  have hy : Function.update x i (y i) = y := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · rw [Function.update_of_ne hj, hxy _ hj]
  have hout := C.eval_update_of_outDeg_input_eq_zero interpretation hd ho x (y i)
  rw [hy, hc, hc] at hout
  exact he (congrFun hout.symm 0)

lemma one_use {p : C.Slot} (hp : C.slotWire p = w) (h : uses C w = 1) :
    w ≠ C.outputs 0 ∧ ∀ q : C.Slot, C.slotWire q = w → q = p := by
  have hd : C.outDeg w ≠ 0 := fun he => C.outDeg_eq_zero_iff.mp he p hp
  have ho : w ≠ C.outputs 0 := by
    intro he
    rw [uses, ite_eq_left he] at h
    omega
  rw [uses, ite_eq_right ho, add_zero] at h
  obtain ⟨q, hq⟩ := C.outDeg_eq_one_iff.mp h
  have hu (r : C.Slot) (hr : C.slotWire r = w) : r = q := by
    have hr' := C.mem_slotReaders.mpr hr
    rw [hq] at hr'
    exact List.mem_singleton.mp hr'
  exact ⟨ho, fun r hr => (hu r hr).trans (hu p hp).symm⟩

/-- A region tracks one original variable. Its only possible exit is the
wire w. All wires in the region have topological rank at most that of w. -/
def Carries (C : Circuit signature n 1) (E : Finset (Fin n)) (w : Wire n C.size) : Prop :=
  ∃ i ∈ E, ∃ U : Set (Wire n C.size), .input i ∈ U ∧ w ∈ U ∧
    (∀ u ∈ U, u.rank ≤ w.rank) ∧ (C.outputs 0 ∈ U → C.outputs 0 = w) ∧
    ∀ p : C.Slot, C.slotWire p ∈ U → C.slotWire p = w ∨ Wire.gate p.1 ∈ U

lemma carries_input (C : Circuit signature n 1) {i : Fin n} (hi : i ∈ E) :
    Carries C E (.input i) :=
  ⟨i, hi, {.input i}, rfl, rfl, fun _ h => (congrArg Wire.rank h).le, fun h => h,
    fun _ h => Or.inl h⟩

/-- A single use extends the region to the consuming gate. -/
lemma Carries.step (hw : Carries C E w) (h : uses C w = 1)
    {p : C.Slot} (hp : C.slotWire p = w) : Carries C E (.gate p.1) := by
  obtain ⟨i, hi, U, hu, _, hr, ho, he⟩ := hw
  obtain ⟨hne, hp'⟩ := one_use hp h
  refine ⟨i, hi, insert (.gate p.1) U, Set.mem_insert_of_mem _ hu, Set.mem_insert _ _, ?_, ?_, ?_⟩
  · intro u h
    rcases h with rfl | h
    · exact le_rfl
    · exact (hr _ h).trans (C.rank_lt_of_slotWire_eq hp).le
  · intro h
    exact h.resolve_right (fun hU => hne (ho hU).symm)
  · intro q hq
    rcases hq with hq | hq
    · exact Or.inl hq
    rcases he q hq with heq | hq'
    · exact Or.inr (Or.inl (congrArg (fun s : C.Slot => Wire.gate s.1) (hp' q heq)))
    · exact Or.inr (Set.mem_insert_of_mem _ hq')

private lemma two_choices (b : Fin 2) : b = 0 ∨ b = 1 := by omega

lemma controlling (op : Op) (a b : Fin (signature.Arity op)) (hne : a ≠ b) :
    ∃ c, ∀ u v : Fin (signature.Arity op) → Bool, u b = c → v b = c →
      interpretation op u = interpretation op v := by
  cases op with
  | const c => exact a.elim0
  | not => exact (hne (Subsingleton.elim a b)).elim
  | and =>
    refine ⟨false, fun u v hu hv => ?_⟩
    rcases two_choices b with rfl | rfl <;> simp [interpretation, hu, hv]
  | or =>
    refine ⟨true, fun u v hu hv => ?_⟩
    rcases two_choices b with rfl | rfl <;> simp [interpretation, hu, hv]

/-- At a binary gate, a single-use wire carrying an essential variable
cannot meet a direct input wire. This also covers repeated arguments. -/
theorem no_direct_neighbor (hc : C.Computes interpretation (single f)) (hf : Resilient f E 1)
    (g : Fin C.size) (a b : Fin (signature.Arity (C.program.lines g).op)) (hab : a ≠ b)
    (hcarry : Carries C E ((C.program.lines g).wires a))
    (huse : uses C ((C.program.lines g).wires a) = 1)
    (j : Fin n) (hj : (C.program.lines g).wires b = .input j) : False := by
  let p : C.Slot := ⟨g, a⟩
  let q : C.Slot := ⟨g, b⟩
  let w := C.slotWire p
  obtain ⟨i, hi, U, hu, _, hr, ho, he⟩ := hcarry
  obtain ⟨hne, hp⟩ := one_use (w := w) (p := p) rfl huse
  have hg : Wire.gate g ∉ U :=
    fun h => (C.rank_lt_of_slotWire_eq (s := p) rfl).not_ge (hr _ h)
  have hout : C.outputs 0 ∉ U := fun h => hne (ho h).symm
  have hij : i ≠ j := by
    rintro rfl
    have hq : (C.program.lines g).wires b ∈ U := by rw [hj]; exact hu
    have heq := hp q ((he q hq).resolve_right hg)
    exact hab (eq_of_heq (Sigma.mk.inj heq.symm).2)
  obtain ⟨c, hctrl⟩ := controlling _ a b hab
  obtain ⟨x, y, hx, hy, hxy, hne'⟩ := hf.fixed hi hij c
  have hgate : C.program.trace interpretation x (.gate g) =
      C.program.trace interpretation y (.gate g) := by
    rw [C.program.trace_gate, C.program.trace_gate]
    apply hctrl
    · rw [hj]; exact hx
    · rw [hj]; exact hy
  have heval : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine C.program.wire_induction
      (P := fun u => u ∉ U →
        C.program.trace interpretation x u = C.program.trace interpretation y u)
      (fun r h => hxy r (fun he => h (he.symm ▸ hu))) ?_ (C.outputs 0) hout
    intro l ih hl
    by_cases hlg : l = g
    · subst l; exact hgate
    rw [C.program.trace_gate, C.program.trace_gate]
    apply congrArg
    funext z
    apply ih
    intro hz
    have heq := hp ⟨l, z⟩ ((he ⟨l, z⟩ hz).resolve_right hl)
    exact hlg (congrArg Sigma.fst heq)
  rw [hc, hc, single_apply, single_apply] at heval
  exact hne' heval

end Unbranched

end QGCT.Quantum
