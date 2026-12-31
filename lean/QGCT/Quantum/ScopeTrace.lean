module

public import QGCT.Quantum.ScopeFront

/-!
# Evaluation of a selected tree in its original circuit

Use actual values at earlier boundary gates and at mask gates
up to the selected root. Later mask and boundary values are irrelevant
and set to false. The substitution on ordinary leaves agrees with
the corresponding local assignments.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

variable {x y z : BitString n} {T H : Finset (Fin n)} {i : Fin n} {t : Fin C.size}

def values (t : Fin C.size) (x : BitString n) : Wire n C.size → Bool
  | .gate g => if g ∈ Z.roots ∧ g < t then signal C g x else false
  | .input j =>
    if h : j ∈ M.S then
      let g := M.read.marker ⟨j,h⟩
      if g ≤ t then signal C g x else false
    else x j

def filled (H : Finset (Fin n)) (z : BitString n)
    (t : Fin C.size) (x : BitString n) (w : Wire n C.size) :=
  (assign (M.S ∪ H)ᶜ z w).getD (Z.values t x w)

lemma bucket_le {g : Fin C.size} (hg : g ∈ Z.bucket t) : g ≤ t := by
  obtain ⟨h,he⟩ := mem_filter.mp hg
  exact (Z.owner_spec g h).1.trans_eq he

lemma raw_value (hs : T ⊆ M.S ∪ H) (hx : Z.Prepared T z x) (hi : i ∈ T)
    (ht : t ∈ Z.selected i) {p : C.Slot} (hp : p.1 ∈ Z.bucket t)
    (ho : p.1 ∉ M.read.marked) {j : Fin n} (he : C.slotWire p = .input j) :
    Z.filled H z t x (.input j) = x j := by
  have hj := M.unmarked_input ho he
  by_cases h : j ∈ M.S ∪ H
  · simp [filled,assign,values,(mem_union.mp h).resolve_left hj,hj]
  have hc := Z.raw_context ht hp he
  have hz := hx j (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hc⟩,fun h' => h (hs h')⟩)
  rw [master,ite_eq_right hj] at hz
  simp [filled,assign,hj,(notMem_union.mp h).2,hz]

lemma tree_value (hs : T ⊆ M.S ∪ H) (hx : Z.Prepared T z x) (hi : i ∈ T)
    (ht : t ∈ Z.selected i) (g : Fin C.size) (hg : g ∈ Z.bucket t) :
    (Z.tree g).run (Z.filled H z t x) = signal C g x := by
  by_cases hm : g ∈ M.read.marked
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    rw [Z.tree_marker,Term.run_atom]
    have h := Z.bucket_le hg
    simp [filled,assign,values,j.property,h]
  rw [tree,ite_eq_right hm,run_build]
  unfold signal traceAt
  rw [C.program.trace_gate]
  apply congrArg
  funext a
  let p : C.Slot := ⟨g,a⟩
  change (Z.below (C.slotWire p)).run _ = traceAt C x (C.slotWire p)
  cases he : C.slotWire p with
  | input j =>
    rw [below,Term.run_atom]
    exact Z.raw_value hs hx hi ht hg hm he
  | gate u =>
    have hu : u < g := C.program.lt_of_lines_wires_eq_gate _ _ _ he
    by_cases hr : u ∈ Z.roots
    · have hut : u < t := hu.trans_le (Z.bucket_le hg)
      rw [Z.below_root hr,Term.run_atom]
      simp [filled,assign,values,hr,hut,signal]
    have ho : p.1 ∈ Z.ordinary := mem_sdiff.mpr ⟨(mem_filter.mp hg).1,hm⟩
    have hb : u ∈ Z.bucket t :=
      mem_filter.mpr ⟨Z.retained_earlier ho he,(Z.owner_slot ho he hr).trans (mem_filter.mp hg).2⟩
    rw [Z.below_inside hr]
    exact tree_value hs hx hi ht u hb
termination_by g.val
decreasing_by exact hu

lemma residue_value (hs : T ⊆ M.S ∪ H) (hx : Z.Prepared T z x) (hi : i ∈ T)
    (ht : t ∈ Z.selected i) :
    (residue Z.tree M.S H z t).run (Z.values t x) = signal C t x := by
  rw [residue,Term.run_replace]
  exact Z.tree_value hs hx hi ht t (Z.self_bucket (Z.selected_subset i ht))

end QGCT.Quantum.Scope.Masking.Anchors
