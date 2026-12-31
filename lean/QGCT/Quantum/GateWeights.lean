module

public import QGCT.Quantum.Unbranched

/-!
# A wire count for unrestricted shared De Morgan circuits

Charge each use of an input three units, doubled on a single-use path
from a protected variable. Charge a gate output two units per use, again
doubled on such a path. A gate can absorb at most four more units than
its output supplies. The input contribution is at least six per protected
variable, and the final readout accounts for at most six units.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum.Unbranched

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}

def singleUse (C : Circuit signature n 1) (E : Finset (Fin n)) (w : Wire n C.size) : Prop :=
  Carries C E w ∧ uses C w = 1

open Classical in
def weight (C : Circuit signature n 1) (E : Finset (Fin n)) (w : Wire n C.size) : ℕ :=
  if singleUse C E w then Wire.elim (fun _ => 6) (fun _ => 4) w
  else Wire.elim (fun _ => 3) (fun _ => 2) w

lemma weight_le (C : Circuit signature n 1) (E : Finset (Fin n)) (w : Wire n C.size) :
    weight C E w ≤ 6 := by
  unfold weight
  split <;> cases w <;> norm_num

lemma weight_le_of_not_single {w : Wire n C.size} (hw : ¬ singleUse C E w) : weight C E w ≤ 3 := by
  rw [weight, ite_eq_right hw]
  cases w <;> norm_num

lemma input_units (hc : C.Computes interpretation (single f)) (hf : Resilient f E 1)
    {i : Fin n} (hi : i ∈ E) : 6 ≤ uses C (.input i) * weight C E (.input i) := by
  have hp := input_used hc hf hi
  by_cases he : uses C (.input i) = 1
  · have hs : singleUse C E (.input i) := ⟨carries_input C hi, he⟩
    rw [weight, ite_eq_left hs, he]
    norm_num
  · have hs : ¬ singleUse C E (.input i) := fun h => he h.2
    rw [weight, ite_eq_right hs, Wire.elim_input]
    omega

lemma gate_units (hn : C.NoDeadGates) (E : Finset (Fin n)) (g : Fin C.size) :
    2 ≤ uses C (.gate g) * weight C E (.gate g) := by
  have := gate_used hn g
  unfold weight
  split <;> rw [Wire.elim_gate] <;> omega

lemma carries_units (hn : C.NoDeadGates) {g : Fin C.size} (hg : Carries C E (.gate g)) :
    4 ≤ uses C (.gate g) * weight C E (.gate g) := by
  have := gate_used hn g
  by_cases he : uses C (.gate g) = 1
  · have hs : singleUse C E (.gate g) := ⟨hg, he⟩
    rw [weight, ite_eq_left hs, he]
    norm_num
  · have hs : ¬ singleUse C E (.gate g) := fun h => he h.2
    rw [weight, ite_eq_right hs, Wire.elim_gate]
    omega

private lemma pair_weights {u v : Wire n C.size} (hu : singleUse C E u)
    (hleft : singleUse C E u → ∀ j, v ≠ .input j)
    (hright : singleUse C E v → ∀ j, u ≠ .input j) :
    weight C E u + weight C E v ≤ 8 := by
  cases v with
  | input i => exact (hleft hu i rfl).elim
  | gate g =>
    rw [weight, ite_eq_left hu, weight]
    split
    · have hne := hright (by assumption)
      cases u with
      | input i => exact (hne i rfl).elim
      | gate k => norm_num
    · cases u <;> norm_num

lemma two_slots (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (g : Fin C.size)
    (a b : Fin (signature.Arity (C.program.lines g).op)) (hab : a ≠ b) :
    weight C E ((C.program.lines g).wires a) + weight C E ((C.program.lines g).wires b) ≤
      4 + uses C (.gate g) * weight C E (.gate g) := by
  have hleft : singleUse C E ((C.program.lines g).wires a) →
      ∀ j, (C.program.lines g).wires b ≠ .input j :=
    fun h j => no_direct_neighbor hc hf g a b hab h.1 h.2 j
  have hright : singleUse C E ((C.program.lines g).wires b) →
      ∀ j, (C.program.lines g).wires a ≠ .input j :=
    fun h j => no_direct_neighbor hc hf g b a hab.symm h.1 h.2 j
  by_cases ha : singleUse C E ((C.program.lines g).wires a)
  · have hg := carries_units hn (ha.1.step ha.2 (p := ⟨g, a⟩) rfl)
    exact (pair_weights ha hleft hright).trans (Nat.add_le_add_left hg 4)
  by_cases hb : singleUse C E ((C.program.lines g).wires b)
  · have hg := carries_units hn (hb.1.step hb.2 (p := ⟨g, b⟩) rfl)
    rw [add_comm (weight _ _ _)]
    exact (pair_weights hb hright hleft).trans (Nat.add_le_add_left hg 4)
  exact (Nat.add_le_add (weight_le_of_not_single ha) (weight_le_of_not_single hb)).trans
    (Nat.add_le_add_left (gate_units hn E g) 4)

/-- Local conservation inequality, counting argument slots with multiplicity. -/
theorem gate_bound (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (g : Fin C.size) :
    (∑ a, weight C E ((C.program.lines g).wires a)) ≤
      4 + uses C (.gate g) * weight C E (.gate g) := by
  have hpair := two_slots hn hc hf g
  generalize C.program.lines g = l at hpair ⊢
  rcases l with ⟨op, wires⟩
  cases op with
  | const b => exact (show (∑ a : Fin 0, weight C E (wires a)) ≤ _ from by simp)
  | not =>
    have h := weight_le C E (wires 0)
    have hu := gate_units hn E g
    change (∑ a : Fin 1, weight C E (wires a)) ≤ _
    rw [Fin.sum_univ_one]
    omega
  | and | or =>
    change (∑ a : Fin 2, weight C E (wires a)) ≤ _
    rw [Fin.sum_univ_two]
    exact hpair 0 1 (show (0 : Fin 2) ≠ 1 by decide)

/-- Sum over uses by first grouping argument slots by their source wire. -/
theorem sum_uses (C : Circuit signature n 1) (v : Wire n C.size → ℕ) :
    (∑ i, uses C (.input i) * v (.input i)) + (∑ g, uses C (.gate g) * v (.gate g)) =
      (∑ g, ∑ a, v ((C.program.lines g).wires a)) + v (C.outputs 0) := by
  have he : (∑ w, C.outDeg w * v w) = ∑ p, v (C.slotWire p) := by
    rw [← sum_fiberwise univ C.slotWire (fun p => v (C.slotWire p))]
    refine sum_congr rfl fun w _ => ?_
    rw [C.outDeg_eq_card_filter]
    have h := sum_congr (s₁ := univ.filter (fun p => C.slotWire p = w)) rfl
      (f := fun p => v (C.slotWire p)) (g := fun _ => v w)
      (fun p hp => congrArg v (mem_filter.mp hp).2)
    rw [h, sum_const, smul_eq_mul]
  calc
    _ = ∑ w, uses C w * v w := by
      rw [← Equiv.sum_comp (Wire.equiv n C.size).symm, Fintype.sum_sum_type]
      rfl
    _ = _ := by
      simp only [uses, add_mul, sum_add_distrib, he, ite_mul, one_mul, zero_mul,
        Fintype.sum_ite_eq', Fintype.sum_sigma]
      rfl

/-- With two or more essential inputs, the output cannot be a raw input. -/
lemma output_gate (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card) : ∃ g, C.outputs 0 = .gate g := by
  cases hout : C.outputs 0 with
  | gate g => exact ⟨g, rfl⟩
  | input i =>
    obtain ⟨j, hj, hji⟩ := exists_mem_ne he i
    obtain ⟨x, y, hxy, hne⟩ := hf.essential hj
    have hx : x i = f x := by
      have h := congrFun (hc x) 0
      simpa only [Circuit.eval, Function.comp_apply, hout, Program.trace_input, single_apply] using h
    have hy : y i = f y := by
      have h := congrFun (hc y) 0
      simpa only [Circuit.eval, Function.comp_apply, hout, Program.trace_input, single_apply] using h
    exact (hne (hx.symm.trans ((hxy _ hji.symm).trans hy))).elim

lemma output_weight_le (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card) : weight C E (C.outputs 0) ≤ 4 := by
  obtain ⟨g, hg⟩ := output_gate hc hf he
  rw [hg]
  unfold weight
  split <;> norm_num

theorem size_of_noDeadGates (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 1) (he : 1 < E.card) : 3 * E.card ≤ 2 * C.size + 2 := by
  have hinput : 6 * E.card ≤ ∑ i, uses C (.input i) * weight C E (.input i) := by
    calc
      _ = ∑ _ ∈ E, 6 := by simp [mul_comm]
      _ ≤ ∑ i ∈ E, uses C (.input i) * weight C E (.input i) :=
        sum_le_sum fun _ hi => input_units hc hf hi
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hgate := sum_le_sum (s := univ) (fun g _ => gate_bound hn hc hf g)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hgate
  have hsum := sum_uses C (weight C E)
  have hout := output_weight_le hc hf he
  omega

end QGCT.Quantum.Unbranched

namespace QGCT.Quantum

variable {n : ℕ} {f : BooleanFunction n} {E : Finset (Fin n)}

/-- No restriction on sharing, fanout, depth, partitions, or schedules.
The circuit is an ordinary CSLib De Morgan DAG. -/
theorem Resilient.size_bound (hf : Resilient f E 1) (he : 1 < E.card)
    {C : Circuit signature n 1} (hc : C.Computes interpretation (single f)) :
    3 * E.card ≤ 2 * C.size + 2 := by
  obtain ⟨C', hn, hs, h, _⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single f) :=
    fun x => (h interpretation x).trans (hc x)
  have := Unbranched.size_of_noDeadGates hn hc' hf he
  omega

theorem Resilient.complexity_bound (hf : Resilient f E 1) (he : 1 < E.card) :
    3 * E.card ≤ 2 * complexity interpretation (single f) + 2 := by
  obtain ⟨C, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  rw [← hs]
  exact hf.size_bound he hc

/-- The directed Hamiltonian predicate on m² original graph bits requires
at least 3m(m-1)/2 - 1 gates in every shared De Morgan DAG. -/
theorem hamiltonian_complexity {m : ℕ} (hm : 4 ≤ m) :
    3 * (m * (m - 1)) ≤ 2 * complexity interpretation (single (directedHamiltonian m)) + 2 := by
  have he : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4 * 3) (Nat.mul_le_mul hm (by omega))
  simpa only [card_arcInputs] using
    (hamiltonian_resilient (m := m) (k := 1) hm).complexity_bound he

end QGCT.Quantum
