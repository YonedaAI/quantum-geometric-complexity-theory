module

public import QGCT.Quantum.BriefFork

/-!
# Ordinary variables outside a maximal packing

A fourth open step is needed only in a fork ending at a common
gate. Variables that cannot be short inputs of pair dominators
therefore need only three open steps.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {i j : Fin n} {g h k p q r s t : Fin C.size} {b c : Bool}

structure Label (A : Finset (Gain C E)) (i : Fin n) : Prop where
  mem : i ∈ E
  free : i ∉ used A
  safe : Safe A 3 (.input i)
  guard : Safe A 4 (.input i) ∨ ¬Brief.Fused C E 3 i
  pair : ∃ g r, g ≠ r ∧ Wire.input i ∈ args C g ∧ Wire.input i ∈ args C r

lemma Safe.before {d : ℕ} {w : Wire n C.size} (h : Safe A (d+1) w) :
    Safe A d w := by
  induction d generalizing w with
  | zero => exact trivial
  | succ d ih => exact fun _ e => ⟨h.gate e,ih (h.tail e)⟩

open Classical in
def labels (A : Finset (Gain C E)) := univ.filter (Label A)

@[simp] lemma mem_labels : i ∈ labels A ↔ Label A i := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

variable {m : ℕ} {G : Circuit signature (m*m) 1}
  {B : Finset (Gain G (arcInputs m))}

lemma labels_count (h : Pack B) :
    m*(m-1) ≤ (labels B).card+(Bridge.singles G).card+
      30*((Bridge.unary G).card+1)+212*B.card := by
  classical
  let D := univ.filter fun i => Wire.input i ∈ danger B 4
  have hd : D.card ≤ (danger B 4).card :=
    card_le_card_of_injOn Wire.input (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ e => Wire.input.inj e)
  have hs : arcInputs m ⊆ labels B ∪ Bridge.singles G ∪ D ∪ used B := by
    intro i hi
    by_cases hu : i ∈ used B
    · exact mem_union_right _ hu
    apply mem_union_left
    by_cases hh : Wire.input i ∈ danger B 4
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
    apply mem_union_left
    by_cases ht : i ∈ Bridge.singles G
    · exact mem_union_right _ ht
    apply mem_union_left
    refine mem_labels.mpr ⟨hi,hu,(safe hh).before,Or.inl (safe hh),?_⟩
    by_contra! he
    apply ht
    refine mem_filter.mpr ⟨hi,?_⟩
    intro p q hp hq
    have hp' := slot_in (C:=G) p
    have hq' := slot_in (C:=G) q
    rw [hp] at hp'
    rw [hq] at hq'
    exact Classical.byContradiction fun h => he _ _ h hp' hq'
  have h₁ := card_le_card hs
  rw [card_arcInputs] at h₁
  have := card_union_le (labels B) (Bridge.singles G)
  have := card_union_le (labels B ∪ Bridge.singles G) D
  have := card_union_le (labels B ∪ Bridge.singles G ∪ D) (used B)
  have := h.bounds
  have := danger_bound h
  omega

open Classical in
def ready (A : Finset (Gain C E)) (i j : Fin n) (b : Bool) :=
  univ.filter fun g => g ∉ spent A ∧ Saved C i j b g

@[simp] lemma mem_ready : g ∈ ready A i j b ↔ g ∉ spent A ∧ Saved C i j b g := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

lemma Fixed.ready {w : Wire n C.size} (h : Fixed C i j b w c)
    (hg : OpenGate A g) (hw : w ∈ args C g) : g ∈ ready A i j b :=
  mem_ready.mpr ⟨hg.outside,h.saved hw⟩

/-- The local charging rules need only two open steps. -/
structure Stem (A : Finset (Gain C E)) (i : Fin n) : Prop where
  mem : i ∈ E
  free : i ∉ used A
  safe : Safe A 2 (.input i)
  pair : ∃ g r, g ≠ r ∧ Wire.input i ∈ args C g ∧ Wire.input i ∈ args C r

lemma Label.stem (a : Label A i) : Stem A i := ⟨a.mem,a.free,a.safe.before,a.pair⟩

lemma Saturated.seed_bound (h : Saturated A) (a : Stem A i) (d : Stem A j) (b : Bool) :
    (ready A i j b).card ≤ 3*({i,j} : Finset (Fin n)).card := by
  by_contra! e
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (Nat.succ_le_iff.mpr e)
  let p : Gain C E := ⟨i,j,b,T,∅,a.mem,d.mem,he,by simp,by simp,
    fun _ hg _ => (mem_ready.mp (ht hg)).2⟩
  have hc : Capped p := by
    change (∅ : Finset (Fin C.size)).card + p.labels.card ≤ 2
    simpa using p.label_count
  refine h.limited p hc (disjoint_left.mpr (fun _ hg => (mem_ready.mp (ht hg)).1)) ?_
  exact disjoint_left.mpr fun x hx => by
    change x ∈ ({i,j} : Finset (Fin n)) at hx
    rcases mem_insert.mp hx with rfl | hx
    · exact a.free
    rw [mem_singleton.mp hx]
    exact d.free

lemma Saturated.seed_one (h : Saturated A) (a : Stem A i) (b : Bool) : (ready A i i b).card ≤ 3 := by
  simpa using h.seed_bound a a b

lemma Saturated.seed_two (h : Saturated A) (a : Stem A i) (d : Stem A j) (b : Bool) :
    (ready A i j b).card ≤ 6 := (h.seed_bound a d b).trans
  (Nat.mul_le_mul_left 3 (show ({i,j} : Finset (Fin n)).card ≤ 2 from
    (card_insert_le _ _).trans (by simp)))

lemma Saturated.seed_tight (h : Saturated A) (a : Stem A i)
    (hg : g ∈ ready A i i b) (hr : r ∈ ready A i i b) (hh : k ∈ ready A i i b)
    (hgr : g ≠ r) (hgk : g ≠ k) (hrk : r ≠ k) {t} (ht : t ∈ ready A i i b) :
    t = g ∨ t = r ∨ t = k := by
  have hs : ({g,r,k} : Finset (Fin C.size)) ⊆ ready A i i b :=
    insert_subset hg (insert_subset hr (singleton_subset_iff.mpr hh))
  have he := eq_of_subset_of_card_le hs ((h.seed_one a b).trans
    (by rw [card_insert_of_notMem (by simp [hgr,hgk]),card_pair hrk]))
  rw [← he] at ht
  simpa using ht

lemma Saturated.bound (h : Saturated A) (a : Label A i) (d : Label A j) (b : Bool) :
    (ready A i j b).card ≤ 3*({i,j} : Finset (Fin n)).card :=
  h.seed_bound a.stem d.stem b

lemma Saturated.one (h : Saturated A) (a : Label A i) (b : Bool) : (ready A i i b).card ≤ 3 :=
  h.seed_one a.stem b

lemma Saturated.two (h : Saturated A) (a : Label A i) (d : Label A j) (b : Bool) :
    (ready A i j b).card ≤ 6 :=
  h.seed_two a.stem d.stem b

lemma Saturated.tight (h : Saturated A) (a : Label A i)
    (hg : g ∈ ready A i i b) (hr : r ∈ ready A i i b) (hh : k ∈ ready A i i b)
    (hgr : g ≠ r) (hgk : g ≠ k) (hrk : r ≠ k) {t} (ht : t ∈ ready A i i b) :
    t = g ∨ t = r ∨ t = k :=
  h.seed_tight a.stem hg hr hh hgr hgk hrk ht

lemma Full.bound (h : Full A) (a : Label A i) (d : Label A j) (b : Bool) :
    (ready A i j b).card ≤ 3*({i,j} : Finset (Fin n)).card :=
  h.saturated.seed_bound a.stem d.stem b

lemma Full.one (h : Full A) (a : Label A i) (b : Bool) : (ready A i i b).card ≤ 3 :=
  h.saturated.seed_one a.stem b

lemma Full.two (h : Full A) (a : Label A i) (d : Label A j) (b : Bool) :
    (ready A i j b).card ≤ 6 :=
  h.saturated.seed_two a.stem d.stem b

lemma Full.tight (h : Full A) (a : Label A i)
    (hg : g ∈ ready A i i b) (hr : r ∈ ready A i i b) (hh : k ∈ ready A i i b)
    (hgr : g ≠ r) (hgk : g ≠ k) (hrk : r ≠ k) {t} (ht : t ∈ ready A i i b) :
    t = g ∨ t = r ∨ t = k :=
  h.saturated.seed_tight a.stem hg hr hh hgr hgk hrk ht

end QGCT.Quantum.Surplus
