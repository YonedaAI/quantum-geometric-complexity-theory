module

public import QGCT.Quantum.ScopeDiscard

/-!
# Splitting retained trees at large total fanout

Each gate carries weight one plus its original outdegree, including
all outgoing uses in discarded and masked gates. Stop accumulation
at every mandatory cut and at each gate reaching the threshold.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

def burden (C : Circuit signature n 1) (g : Fin C.size) := 1+C.outDeg (.gate g)

def work : Wire n C.size → ℕ
  | .input _ => 0
  | .gate g =>
    let v := burden C g + if g ∈ M.read.marked then 0 else
      ∑ a, work ((C.program.lines g).wires a)
    if g ∈ Z.sinks ∨ k ≤ v then 0 else v
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq g rfl a

def span (g : Fin C.size) :=
  burden C g + if g ∈ M.read.marked then 0 else
    ∑ a, Z.work ((C.program.lines g).wires a)

def roots := Z.retained.filter fun g => g ∈ Z.sinks ∨ k ≤ Z.span g

def extra := Z.roots \ Z.sinks

lemma root_mem {g : Fin C.size} (hg : g ∈ Z.roots) : g ∈ Z.retained :=
  (mem_filter.mp hg).1

lemma sink_root {g : Fin C.size} (h : g ∈ Z.sinks) : g ∈ Z.roots :=
  mem_filter.mpr ⟨Z.sinks_subset h,Or.inl h⟩

lemma out_root : M.out ∈ Z.roots := Z.sink_root (mem_union_left _ Z.output)

lemma roots_card : Z.roots.card ≤ Z.Z.card + Z.excess + Z.extra.card := by
  have hs : Z.sinks ⊆ Z.roots := fun _ h => Z.sink_root h
  have h : Z.extra.card + Z.sinks.card = Z.roots.card := card_sdiff_add_card_eq_card hs
  have := Z.sinks_card
  omega

lemma single_slot {g : Fin C.size} (h : g ∈ Z.retained) (hr : g ∉ Z.roots) :
    degree C Z.ordinary (.gate g) = 1 := Z.single_use h (fun hs => hr (Z.sink_root hs))

lemma work_gate (g : Fin C.size) : Z.work (.gate g) =
    if g ∈ Z.sinks ∨ k ≤ Z.span g then 0 else Z.span g := by
  rw [work]
  rfl

lemma work_le (w : Wire n C.size) : Z.work w ≤ k := by
  cases w with
  | input i => rw [work]; exact Nat.zero_le _
  | gate g =>
    rw [Z.work_gate]
    split
    · exact Nat.zero_le _
    · rename_i h
      exact le_of_not_ge (fun hc => h (Or.inr hc))

lemma root_work {g : Fin C.size} (h : g ∈ Z.roots) : Z.work (.gate g) = 0 := by
  rw [Z.work_gate,ite_eq_left (mem_filter.mp h).2]

lemma inside_work {g : Fin C.size} (h : g ∈ Z.retained) (hr : g ∉ Z.roots) :
    Z.work (.gate g) = Z.span g := by
  rw [Z.work_gate,ite_eq_right (fun h' => hr (mem_filter.mpr ⟨h,h'⟩))]

lemma child_work (g : Fin C.size) :
    (∑ a, Z.work ((C.program.lines g).wires a)) ≤ 2*k := by
  refine (sum_le_sum (s:=univ) (fun _ _ => Z.work_le _)).trans ?_
  simpa [sum_const,smul_eq_mul] using Nat.mul_le_mul_right k (arity C g)

lemma span_le (g : Fin C.size) : Z.span g ≤ burden C g + 2*k := by
  have := Z.child_work g
  unfold span
  split <;> omega

lemma total_burden (C : Circuit signature n 1) :
    (∑ g, burden C g) ≤ 3*C.size := by
  simp only [burden,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  have := gate_total C
  omega

end QGCT.Quantum.Scope.Masking.Anchors
