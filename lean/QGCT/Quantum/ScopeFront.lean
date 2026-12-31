module

public import QGCT.Quantum.ScopeContext
public import QGCT.Quantum.ScopeReadout

/-!
# Tracing changes before the first changed root

A changed retained gate belongs to a selected tree. A changed
discarded gate can reach only slots in the prescribed vicinity.
A changing mask must itself be one of the target coordinates.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

variable {x y z : BitString n} {T : Finset (Fin n)} {g t : Fin C.size}

abbrev signal (C : Circuit signature n 1) (g : Fin C.size) (x : BitString n) :=
  traceAt C x (.gate g)

def Earlier (x y : BitString n) (t : Fin C.size) : Prop :=
  ∀ g ∈ Z.roots, g < t → signal C g x = signal C g y

def Prepared (T : Finset (Fin n)) (z x : BitString n) : Prop :=
  Fixed x (master M z) (T.biUnion Z.context \ T)

lemma prepared_other (hp : Z.Prepared T z x) (hxy : Varies x y T) : Z.Prepared T z y :=
  fun _ hj => (hxy _ (mem_sdiff.mp hj).2).symm.trans (hp _ hj)

structure Entered (i : Fin n) (p : C.Slot) : Prop where
  seen : p.1 ∈ Z.retained → p ∈ Z.vicinity i
  lost : p.1 ∈ Z.discarded → M.reach p.1 ⊆ Z.vicinity i
  part : p.1 ∈ Z.ordinary → Z.owner p.1 ∈ Z.selected i

structure Front (T : Finset (Fin n)) (g : Fin C.size) : Prop where
  kept : g ∈ Z.retained → ∃ i ∈ T, Z.owner g ∈ Z.selected i
  lost : g ∈ Z.discarded → ∃ i ∈ T, M.reach g ⊆ Z.vicinity i
  mask : ∀ j : ↥M.S, g = M.read.marker j → j.val ∈ T

lemma enter_input {i : Fin n} {p : C.Slot} (he : C.slotWire p = .input i) :
    Z.Entered i p := by
  have h := Z.direct_start he
  exact ⟨Z.enters_retained h,Z.enters_discarded h,
    fun ht => Z.selects (mem_sdiff.mp ht).1 he⟩

lemma enter_gate {p : C.Slot} (hm : M.read.marked ⊆ Z.retained)
    (he : C.slotWire p = .gate g) (hs : g ∉ Z.roots) (hf : Z.Front T g) :
    ∃ i ∈ T, Z.Entered i p := by
  by_cases ht : g ∈ Z.retained
  · obtain ⟨i,hi,h⟩ := hf.kept ht
    have hp := Z.interior_start ht hs h he
    exact ⟨i,hi,Z.enters_retained hp,Z.enters_discarded hp,fun ho => by
      rw [← Z.owner_slot ho he hs];exact h⟩
  obtain ⟨i,hi,h⟩ := hf.lost (mem_compl.mpr ht)
  refine ⟨i,hi,fun _ => h (M.immediate he),?_,fun ho => (ht (Z.retained_earlier ho he)).elim⟩
  intro hp
  exact Subset.trans (M.reach_step ⟨fun hh => (mem_compl.mp hp) (hm hh),p,rfl,he⟩) h

lemma front_of_entry {p : C.Slot} {i : Fin n} (hm : M.read.marked ⊆ Z.retained)
    (hi : i ∈ T) (he : Z.Entered i p) (hx : Z.Prepared T z x) (hxy : Varies x y T)
    (hne : signal C p.1 x ≠ signal C p.1 y) : Z.Front T p.1 := by
  have hj (j : ↥M.S) (heq : p.1 = M.read.marker j) : j.val ∈ T := by
    by_contra hn
    have hs := he.seen (heq.symm ▸ hm (M.read.marker_mem j))
    have h : j.val ∈ Z.context i := mem_union_right _ (M.watch hs heq)
    have hz := hx j.val (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,h⟩,hn⟩)
    rw [master,ite_eq_left j.property] at hz
    rw [heq] at hne
    exact hne (M.read.masked j x y hz ((hxy _ hn).symm.trans hz))
  refine ⟨?_,fun hd => ⟨i,hi,he.lost hd⟩,hj⟩
  intro ht
  by_cases h : p.1 ∈ M.read.marked
  · obtain ⟨j,_,heq⟩ := mem_image.mp h
    refine ⟨j.val,hj j heq.symm,?_⟩
    rw [← heq]
    exact Z.selects (hm (M.read.marker_mem j)) (M.read.source j)
  exact ⟨i,hi,he.part (mem_sdiff.mpr ⟨ht,h⟩)⟩

lemma changed_slot (hne : signal C g x ≠ signal C g y) :
    ∃ a, traceAt C x ((C.program.lines g).wires a) ≠
      traceAt C y ((C.program.lines g).wires a) := by
  by_contra! h
  apply hne
  unfold signal traceAt
  rw [C.program.trace_gate,C.program.trace_gate]
  exact congrArg _ (funext h)

lemma front (hm : M.read.marked ⊆ Z.retained) (hx : Z.Prepared T z x) (hxy : Varies x y T)
    (ha : Z.Earlier x y t) (g : Fin C.size) (hg : g ≤ t)
    (hne : signal C g x ≠ signal C g y) : Z.Front T g := by
  obtain ⟨a,h⟩ := changed_slot hne
  let p : C.Slot := ⟨g,a⟩
  change traceAt C x (C.slotWire p) ≠ traceAt C y (C.slotWire p) at h
  cases he : C.slotWire p with
  | input i =>
    rw [he] at h
    have hi : i ∈ T := by_contra (fun h' => h (hxy _ h'))
    exact Z.front_of_entry hm hi (Z.enter_input he) hx hxy hne
  | gate u =>
    rw [he] at h
    have hu : u < g := C.program.lt_of_lines_wires_eq_gate _ _ _ he
    have hr : u ∉ Z.roots := fun hr => h (ha _ hr (hu.trans_le hg))
    have hf := front hm hx hxy ha u (hu.le.trans hg) h
    obtain ⟨i,hi,he'⟩ := Z.enter_gate hm he hr hf
    exact Z.front_of_entry hm hi he' hx hxy hne
termination_by g.val
decreasing_by exact hu

end QGCT.Quantum.Scope.Masking.Anchors
