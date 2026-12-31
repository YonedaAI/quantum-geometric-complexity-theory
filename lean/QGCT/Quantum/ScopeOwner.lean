module

public import QGCT.Quantum.ScopeLedger

/-!
# Assigning a retained gate to a unique tree

Follow the unique ordinary successor until reaching a root.
All nonroot wires between retained, unmasked gates stay within
one piece. This gives exact control of each piece's fanout.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

variable {g r : Fin C.size}

lemma next_slot (h : g ∈ Z.retained \ Z.roots) :
    ∃ p : C.Slot, p.1 ∈ Z.ordinary ∧ C.slotWire p = .gate g := by
  rw [← degree_pos,Z.single_slot (mem_sdiff.mp h).1 (mem_sdiff.mp h).2]
  exact Nat.zero_lt_one

def link (h : g ∈ Z.retained \ Z.roots) := (Z.next_slot h).choose

lemma link_ordinary (h : g ∈ Z.retained \ Z.roots) : (Z.link h).1 ∈ Z.ordinary :=
  (Z.next_slot h).choose_spec.1

lemma link_wire (h : g ∈ Z.retained \ Z.roots) : C.slotWire (Z.link h) = .gate g :=
  (Z.next_slot h).choose_spec.2

lemma link_lt (h : g ∈ Z.retained \ Z.roots) : g < (Z.link h).1 :=
  C.program.lt_of_lines_wires_eq_gate _ _ _ (Z.link_wire h)

lemma link_eq (h : g ∈ Z.retained \ Z.roots) {p : C.Slot}
    (hp : p.1 ∈ Z.ordinary) (he : C.slotWire p = .gate g) : Z.link h = p := by
  have h' := Z.single_slot (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  unfold degree at h'
  apply (card_le_one.mp h'.le)
  · exact mem_filter.mpr ⟨(mem_slots _ _).mpr (Z.link_ordinary h),Z.link_wire h⟩
  · exact mem_filter.mpr ⟨(mem_slots _ _).mpr hp,he⟩

def owner (g : Fin C.size) : Fin C.size :=
  if h : g ∈ Z.retained \ Z.roots then owner (Z.link h).1 else g
termination_by C.size-g.val
decreasing_by have := Z.link_lt h; omega

lemma owner_root (h : g ∈ Z.roots) : Z.owner g = g := by
  rw [owner,dite_eq_right (fun h' => (mem_sdiff.mp h').2 h)]

lemma owner_link (h : g ∈ Z.retained \ Z.roots) : Z.owner g = Z.owner (Z.link h).1 := by
  rw [owner,dite_eq_left h]

lemma owner_spec (g : Fin C.size) (h : g ∈ Z.retained) :
    g ≤ Z.owner g ∧ Z.owner g ∈ Z.roots := by
  by_cases hr : g ∈ Z.roots
  · rw [Z.owner_root hr]
    exact ⟨le_rfl,hr⟩
  have h' := mem_sdiff.mpr ⟨h,hr⟩
  have hh := owner_spec (Z.link h').1 (mem_sdiff.mp (Z.link_ordinary h')).1
  rw [Z.owner_link h']
  exact ⟨(Z.link_lt h').le.trans hh.1,hh.2⟩
termination_by C.size-g.val
decreasing_by have := Z.link_lt h'; omega

lemma owner_slot {p : C.Slot} (hp : p.1 ∈ Z.ordinary) (he : C.slotWire p = .gate g)
    (hr : g ∉ Z.roots) : Z.owner g = Z.owner p.1 := by
  have h := mem_sdiff.mpr ⟨Z.retained_earlier hp he,hr⟩
  rw [Z.owner_link h,Z.link_eq h hp he]

def bucket (r : Fin C.size) := Z.retained.filter fun g => Z.owner g = r

lemma self_bucket (hr : r ∈ Z.roots) : r ∈ Z.bucket r :=
  mem_filter.mpr ⟨Z.root_mem hr,Z.owner_root hr⟩

lemma bucket_closed (r : Fin C.size) : Z.Closed (Z.bucket r) := by
  intro g hg
  have sub : Z.bucket r \ M.read.marked ⊆ Z.ordinary :=
    sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  split
  · rename_i h
    obtain ⟨ht,he⟩ := mem_filter.mp h
    have hz := mem_sdiff.mpr ⟨ht,hg⟩
    apply le_antisymm ((degree_mono C _ sub _).trans (Z.single_slot ht hg).le)
    have hm := mem_sdiff.mp (Z.link_ordinary hz)
    refine (degree_pos _ _).mpr ⟨Z.link hz,mem_sdiff.mpr ⟨?_,hm.2⟩,Z.link_wire hz⟩
    exact mem_filter.mpr ⟨hm.1,(Z.owner_link hz).symm.trans he⟩
  rename_i h
  apply Nat.eq_zero_of_not_pos
  intro hp
  obtain ⟨p,hp,he⟩ := (degree_pos _ _).mp hp
  exact h (mem_filter.mpr ⟨Z.retained_earlier (sub hp) he,
    (Z.owner_slot (sub hp) he hg).trans (mem_filter.mp (mem_sdiff.mp hp).1).2⟩)

lemma inside_burden (hr : r ∈ Z.roots) :
    (∑ g ∈ (Z.bucket r).erase r, burden C g) ≤ 2*k := by
  have h := Z.closed_span (T:=Z.bucket r) (filter_subset _ _) (Z.bucket_closed r)
  have he : Z.bucket r ∩ Z.roots = {r} := by
    ext g
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hg,hg'⟩
      exact (Z.owner_root hg').symm.trans (mem_filter.mp hg).2
    rintro rfl
    exact ⟨Z.self_bucket hr,hr⟩
  rw [he,sum_singleton,← sum_erase_add _ _ (Z.self_bucket hr)] at h
  have := Z.span_le r
  omega

lemma bucket_size (hr : r ∈ Z.roots) :
    (Z.bucket r).card ≤ 2*k+1 ∧
    (∑ g ∈ (Z.bucket r).erase r, C.outDeg (.gate g)) ≤ 2*k := by
  have h := Z.inside_burden hr
  simp [burden,sum_add_distrib,card_erase_of_mem (Z.self_bucket hr)] at h
  omega

end QGCT.Quantum.Scope.Masking.Anchors
