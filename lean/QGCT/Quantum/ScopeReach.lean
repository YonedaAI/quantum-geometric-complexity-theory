module

public import QGCT.Quantum.ScopeMasks

/-!
# Retaining the ordinary ancestors of a sparse set of gates

A path may start at a mask gate, but may not enter one. Select
anchors so that every discarded gate reaches fewer than k² slots,
including slots entering masks. The output is always an anchor.
-/

@[expose] public section

noncomputable section

open Classical Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (M : Masking C A) {g h t : Fin C.size} {p : C.Slot}

def step (g h : Fin C.size) : Prop :=
  h ∉ M.read.marked ∧ ∃ p : C.Slot, p.1 = h ∧ C.slotWire p = .gate g

abbrev path := Relation.ReflTransGen M.step

def reach (g : Fin C.size) :=
  (univ : Finset C.Slot).filter fun p => ∃ h, M.path g h ∧ C.slotWire p = .gate h

def keep (Z : Finset (Fin C.size)) :=
  univ.filter fun g => ∃ t ∈ Z, M.path g t

lemma path_le (h : M.path g t) : g ≤ t := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨_,p,rfl,hp⟩ := h
    exact ih.trans (C.program.lt_of_lines_wires_eq_gate _ _ _ hp).le

lemma reach_step (h : M.step g t) : M.reach t ⊆ M.reach g := by
  intro p hp
  obtain ⟨h',hh,he⟩ := (mem_filter.mp hp).2
  exact mem_filter.mpr ⟨mem_univ _,h',hh.head h,he⟩

lemma immediate (hp : C.slotWire p = .gate g) : p ∈ M.reach g :=
  mem_filter.mpr ⟨mem_univ _,g,.refl,hp⟩

lemma reaches_later (hp : p ∈ M.reach g) : g < p.1 := by
  obtain ⟨h,hh,he⟩ := (mem_filter.mp hp).2
  exact (M.path_le hh).trans_lt (C.program.lt_of_lines_wires_eq_gate _ _ _ he)

lemma keep_seed {Z : Finset (Fin C.size)} (hg : g ∈ Z) : g ∈ M.keep Z :=
  mem_filter.mpr ⟨mem_univ _,g,hg,.refl⟩

lemma keep_earlier {Z : Finset (Fin C.size)} (ht : t ∈ M.keep Z)
    (h : M.path g t) : g ∈ M.keep Z := by
  obtain ⟨a,ha,hh⟩ := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_univ _,a,ha,h.trans hh⟩

lemma keep_next {Z : Finset (Fin C.size)} (hg : g ∈ M.keep Z) (hz : g ∉ Z) :
    ∃ t ∈ M.keep Z, M.step g t := by
  obtain ⟨a,ha,hh⟩ := (mem_filter.mp hg).2
  rcases hh.cases_head with rfl | ⟨t,ht,h⟩
  · exact (hz ha).elim
  exact ⟨t,mem_filter.mpr ⟨mem_univ _,a,ha,h⟩,ht⟩

structure Anchors (k : ℕ) where
  Z : Finset (Fin C.size)
  output : M.out ∈ Z
  cost : k*Z.card ≤ 3*C.size+k
  sparse : ∀ g ∉ M.keep Z, (M.reach g).card < k*k

theorem anchors (hk : 0 < k) : Nonempty (M.Anchors k) := by
  obtain ⟨T,D,hc,hs⟩ := sparse_cover M.reach hk
  let source : C.Slot → Fin C.size :=
    fun p => Wire.elim (fun _ => M.out) id (C.slotWire p)
  let Z := insert M.out (D ∪ T.image source)
  refine ⟨⟨Z,mem_insert_self _ _,?_,?_⟩⟩
  · rw [Fintype.card_fin] at hc
    have hz : Z.card ≤ T.card + D.card + 1 := by
      have := card_insert_le M.out (D ∪ T.image source)
      have := card_union_le D (T.image source)
      have h : (T.image source).card ≤ T.card := card_image_le
      unfold Z
      omega
    have h := Nat.mul_le_mul_left k hz
    rw [Nat.mul_add,Nat.mul_one] at h
    have := total_slots C
    omega
  intro g hg
  refine hs g (fun h => hg (M.keep_seed (mem_insert_of_mem (mem_union_left _ h))))
    (disjoint_left.mpr ?_)
  intro p hp ht
  obtain ⟨a,ha,he⟩ := (mem_filter.mp hp).2
  have h₁ : source p = a := by simp [source,he]
  have h₂ : a ∈ Z := mem_insert_of_mem (mem_union_right _
    (mem_image.mpr ⟨p,ht,h₁⟩))
  exact hg (M.keep_earlier (M.keep_seed h₂) ha)

def watches (T : Finset C.Slot) : Finset (Fin n) :=
  (univ.filter fun i : ↥M.S => M.read.marker i ∈ T.image Sigma.fst).image Subtype.val

lemma watch {T : Finset C.Slot} {i : ↥M.S} (hp : p ∈ T) (he : p.1 = M.read.marker i) :
    i.val ∈ M.watches T :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨p,hp,he⟩⟩,rfl⟩

lemma watches_card (T : Finset C.Slot) : (M.watches T).card ≤ T.card := by
  apply card_image_le.trans
  rw [← card_image_of_injective _ M.unique]
  exact (card_le_card (image_subset_iff.mpr fun _ hi => (mem_filter.mp hi).2)).trans card_image_le

lemma self_unwatched (i : ↥M.S) : i.val ∉ M.watches (M.reach (M.read.marker i)) := by
  intro h
  obtain ⟨j,hj,hij⟩ := mem_image.mp h
  obtain rfl : j = i := Subtype.ext hij
  obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hj).2
  exact (M.reaches_later hp).ne he.symm

end QGCT.Quantum.Scope.Masking
