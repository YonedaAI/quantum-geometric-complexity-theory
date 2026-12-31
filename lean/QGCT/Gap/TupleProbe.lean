module

public import QGCT.Gap.TupleScalar

/-!
# Three local observations on a simultaneous readout

At each address consisting of one marked bit, keep every
nonconstant restricted signal. Record the first time the
address produces a nonconstant deviation from zero-address
behavior. Separately record the first time one wire sees
both this address and any smaller one.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}


def sees (z : BooleanFunction (n+(k+1))) (i : Fin (k+1)) :=
  z ∘ pin n (mark i) ≠ z ∘ pin n (blank k)

def records (z : BooleanFunction (n+(k+1))) (j : Fin (k+1) × Bool) :=
  sees z j.1 ∧ if j.2 then Cut.Live (pin n (mark j.1)) z else ∃ i < j.1, sees z i

def marks (U : Pool (n+(k+1))) : Finset (Fin (k+1) × Bool) :=
  univ.filter fun j => ∃ z ∈ U, records z j

def images (U : Pool (n+(k+1))) : Pool n :=
  {f | ∃ i : Fin (k+1), f ∈ Cut.project (pin n (mark i)) U}

def volume (U : Pool (n+(k+1))) := (images U).ncard + (marks U).card

theorem mem_marks {a : Fin (k+1) × Bool} : a ∈ marks U ↔ ∃ z ∈ U, records z a := by
  simp [marks]

theorem marks_mono (h : U ⊆ V) : marks U ⊆ marks V := by
  intro a ha
  obtain ⟨z,hz,hv⟩ := mem_marks.mp ha
  exact mem_marks.mpr ⟨z,h hz,hv⟩

theorem marks_union (U V : Pool (n+(k+1))) : marks (U ∪ V) = marks U ∪ marks V := by
  ext a
  simp [mem_marks,or_and_right,exists_or]

theorem marks_square (U V : Pool (n+(k+1))) :
    (marks (U ∪ V)).card + (marks (U ∩ V)).card ≤ (marks U).card + (marks V).card := by
  have ht : marks (U ∩ V) ⊆ marks U ∩ marks V :=
    subset_inter (marks_mono Set.inter_subset_left) (marks_mono Set.inter_subset_right)
  rw [marks_union]
  exact (Nat.add_le_add_left (card_le_card ht) _).trans_eq (card_union_add_card_inter _ _)

theorem images_mono (h : U ⊆ V) : images U ⊆ images V := by
  rintro _ ⟨i,hi⟩
  exact ⟨i,Cut.project_mono _ h hi⟩

theorem images_union (U V : Pool (n+(k+1))) : images (U ∪ V) = images U ∪ images V := by
  ext f
  simp [images,Cut.project_union,exists_or]

@[simp] theorem marks_empty : marks (∅ : Pool (n+(k+1))) = ∅ := by ext a; simp [mem_marks]

@[simp] theorem images_empty : images (∅ : Pool (n+(k+1))) = ∅ := by ext f; simp [images]

theorem images_inputs (n k : ℕ) : images (inputs (n+(k+1))) ⊆ inputs n := by
  rintro _ ⟨i,hi⟩
  exact Cut.project_inputs (Indicator.pin_simple _ _) hi

theorem absent (i : Fin (n+(k+1))) (a : Fin (k+1) × Bool) :
    ¬ records (fun x => x i) a := by
  cases i using Fin.addCases with
  | left j =>
    rintro ⟨h,_⟩
    exact h (funext fun x => by simp [pin])
  | right j =>
    rintro ⟨h,h'⟩
    have he {i} (hs : sees (fun x : BitString (n+(k+1)) => x (Fin.natAdd n j)) i) : j = i := by
      by_contra hn
      exact hs (funext fun x => by simp [pin,mark,blank,hn])
    split at h'
    · exact h' ⟨_,funext fun x => Fin.append_right _ _ _⟩
    obtain ⟨i,hi,hs⟩ := h'
    exact hi.ne ((he hs).symm.trans (he h))

@[simp] theorem marks_inputs (n k : ℕ) : marks (inputs (n+(k+1))) = ∅ := by
  ext a
  simp only [mem_marks,notMem_empty,iff_false]
  rintro ⟨_,⟨i,rfl⟩,h⟩
  exact absent i a h

end Probe

end QGCT.Gap.Tuple
