module

public import QGCT.Quantum.GuardCone

/-!
# Compatible local restrictions at the last stage

Pins for bypassed gates are taken from the common assignment.
Every mask controlled at a boundary uses its own surviving input,
which is disjoint from all of those pins.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Chart C A} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

variable {g h t : Fin C.size}

open Classical

def watched (R : D.Masks k) (t : Fin C.size) :=
  (univ.filter fun j : ↥(D.labels k) => R.marker j ∈ D.readers (.gate t)).image Subtype.val

lemma watches (R : D.Masks k) {j : ↥(D.labels k)} (h : R.marker j ∈ D.readers (.gate t)) :
    j.val ∈ watched R t := mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma watched_card (R : D.Masks k) (t : Fin C.size) :
    (watched R t).card ≤ (D.readers (.gate t)).card := by
  apply card_image_le.trans
  rw [← card_image_of_injective _ R.unique]
  exact card_le_card (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)

def mark (R : D.Masks k) (i : Fin n) :=
  if h : i ∈ D.labels k then R.marker ⟨i,h⟩ else D.out

def owner (i : Fin n) := K.endpoint (mark R i)

def background (R : D.Masks k) (i : Fin n) :=
  if h : i ∈ D.labels k then R.bit ⟨i,h⟩ else D.z i

def assignment (i : Fin n) :=
  D.shield (.input i) ∪ (K.cone (mark R i)).biUnion
    (fun g => D.shield (.gate g) ∪ watched R g)

def footprint (k P : ℕ) := k*P + span k*(k*P+k)

def amount (k P : ℕ) := footprint k P + 3*(k*P)+1

variable {i : Fin n}

lemma mark_live (R : D.Masks k) (i : Fin n) : mark R i ∈ D.live := by
  rw [mark]
  split
  · exact R.marker_live _
  exact D.keep

lemma mark_eq (R : D.Masks k) (i : ↥(D.labels k)) : mark R i.val = R.marker i := by
  rw [mark,dite_eq_left i.property]

lemma controls (R : D.Masks k) (i : ↥(D.labels k)) : background R i.val = R.bit i := by
  rw [background,dite_eq_left i.property]

lemma agrees (R : D.Masks k) (w : Wire n C.size) :
    Fixed (background R) D.z (D.shield w) := by
  intro i hi
  have hn : i ∉ D.labels k := fun h => disjoint_left.mp (D.shield_free w) hi (D.labels_sub k h)
  rw [background,dite_eq_right hn]

lemma assignment_card (hb : D.Bound P) (hi : i ∈ D.labels k) :
    (K.assignment i).card ≤ footprint k P := by
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((D.shield_card hb _).trans (Nat.mul_le_mul_right _ (D.label_expense hi))) ?_)
  refine (Scope.Masking.Anchors.union_cost ?_).trans
    (Nat.mul_le_mul_right _ (K.cone_card (mark_live R i)))
  intro g hg
  have h := K.cone_light (mark_live R i) hg
  unfold weight at h
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((D.shield_card hb _).trans (Nat.mul_le_mul_right _ (by omega)))
    ((watched_card R _).trans (by omega)))

def Ready (T : Finset (Fin n)) (x : BitString n) :=
  Fixed x (background R) (T.biUnion K.assignment \ T)

lemma ready_guard {T : Finset (Fin n)} {x : BitString n} (hs : T ⊆ D.labels k)
    (hx : K.Ready T x) (hi : i ∈ T) {w : Wire n C.size}
    (hw : D.shield w ⊆ K.assignment i) : Fixed x D.z (D.shield w) := by
  intro j hj
  have hn : j ∉ T := fun h => disjoint_left.mp (D.shield_free w) hj (D.labels_sub _ (hs h))
  exact (hx _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hw hj⟩,hn⟩)).trans
    (agrees R w j hj)

lemma ready_mask {T : Finset (Fin n)} {x : BitString n} (hx : K.Ready T x) (hi : i ∈ T)
    (ht : t ∈ K.cone (mark R i)) {j : ↥(D.labels k)}
    (he : R.marker j ∈ D.readers (.gate t)) (hn : j.val ∉ T) :
    x j.val = R.bit j := by
  have hm : j.val ∈ K.assignment i := mem_union_right _
    (mem_biUnion.mpr ⟨_,ht,mem_union_right _ (watches R he)⟩)
  exact (hx _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hm⟩,hn⟩)).trans (controls R j)

end QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut
