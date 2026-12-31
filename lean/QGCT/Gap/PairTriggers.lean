module

public import QGCT.Gap.PairPositive

/-!
# Disjoint witnesses to the activity of negations

A trigger is the exact set of one or two blocks touched by
a row on which a negated signal drops from its value at zero.
The complement of a maximal disjoint family of triggers
passes all the directional tests.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {I : Type} {c : I × Vertex ↪ Fin n}

variable [DecidableEq I] {x : Wire n} {S T : Finset I}
  {A : Finset (Wire n)} {K : Finset (Finset I)}

def Falls (c : I × Vertex ↪ Fin n) (x : Wire n) (T : Finset I) :=
  x (ground n) = true ∧ ∃ i j, T = {i.1,j.1} ∧ x (line (c i) (c j)) = false

theorem Falls.nonempty (h : Falls c x T) : T.Nonempty := by
  obtain ⟨_,i,j,rfl,_⟩ := h
  exact insert_nonempty _ _

theorem Falls.card (h : Falls c x T) : T.card ≤ 2 := by
  obtain ⟨_,i,j,rfl,_⟩ := h
  exact card_le_two

theorem failure (h : ¬ High (rows (restrict c S)) x) : ∃ T ⊆ S, Falls c x T := by
  unfold High at h
  push Not at h
  obtain ⟨hg,a,ha,he⟩ := h
  rcases ha with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
  · exact (he hg).elim
  · let u : I × Vertex := (i.1.val,i.2)
    have hl : line (c u) (c u) = point (restrict c S i) := by
      change _ = point (c u)
      ext l
      simp [line,point]
    refine ⟨{u.1,u.1},by simp [u,i.1.property],hg,u,u,rfl,?_⟩
    rw [hl]
    exact Bool.eq_false_iff.mpr he
  exact ⟨{i.1.val,j.1.val},by simp [insert_subset_iff,i.1.property,j.1.property],hg,
    (i.1.val,i.2),(j.1.val,j.2),rfl,Bool.eq_false_iff.mpr he⟩

def Packing (c : I × Vertex ↪ Fin n) (A : Finset (Wire n)) (K : Finset (Finset I)) :=
  (K : Set (Finset I)).PairwiseDisjoint id ∧ ∀ T ∈ K, ∃ x ∈ A, Falls c x T

theorem Packing.card (h : Packing c A K) : (K.biUnion id).card ≤ K.card * 2 := by
  apply card_biUnion_le.trans
  have hs (T) (ht : T ∈ K) : T.card ≤ 2 := by
    obtain ⟨_,_,he⟩ := h.2 T ht
    exact he.card
  simpa using sum_le_sum hs

theorem Packing.more (h : Packing c A K) (hx : x ∈ A) (hf : Falls c x T)
    (hd : Disjoint T (K.biUnion id)) :
    T ∉ K ∧ Packing c A (insert T K) := by
  constructor
  · intro he
    obtain ⟨i,hi⟩ := hf.nonempty
    exact disjoint_left.mp hd hi (mem_biUnion.mpr ⟨T,he,hi⟩)
  constructor
  · rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨h.1,fun U hu _ => disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp hd hi (mem_biUnion.mpr ⟨U,hu,hj⟩)⟩
  intro U hu
  rcases mem_insert.mp hu with rfl|hu
  · exact ⟨_,hx,hf⟩
  exact h.2 U hu

variable [Fintype I]

def supports (c : I × Vertex ↪ Fin n) (A : Finset (Wire n)) :=
  univ.filter (Packing c A)

def width (c : I × Vertex ↪ Fin n) (A : Finset (Wire n)) :=
  (supports c A).sup Finset.card

@[simp] theorem mem_supports : K ∈ supports c A ↔ Packing c A K := by simp [supports]

theorem Packing.bound (h : Packing c A K) : K.card ≤ width c A := le_sup (mem_supports.mpr h)

theorem maximal (c : I × Vertex ↪ Fin n) (A : Finset (Wire n)) :
    ∃ K, Packing c A K ∧ K.card = width c A ∧
      ∀ x ∈ A, High (rows (restrict c (univ \ K.biUnion id))) x := by
  obtain ⟨K,hk,hm⟩ := (supports c A).exists_max_image Finset.card ⟨∅,by simp [Packing]⟩
  have hp := mem_supports.mp hk
  refine ⟨K,hp,le_antisymm hp.bound (Finset.sup_le hm),?_⟩
  intro x hx
  by_contra hn
  obtain ⟨T,ht,hf⟩ := failure hn
  obtain ⟨he,hu⟩ := hp.more hx hf (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ht hi)).2 hj)
  have hc := hm _ (mem_supports.mpr hu)
  rw [card_insert_of_notMem he] at hc
  omega

theorem width_le_sum (c : I × Vertex ↪ Fin n) (A : Finset (Wire n)) :
    width c A ≤ ∑ x ∈ A, width c {x} := by
  obtain ⟨K,hk,he,_⟩ := maximal c A
  let L (x : Wire n) := K.filter (Falls c x)
  have hs : K ⊆ A.biUnion L := by
    intro T ht
    obtain ⟨x,hx,hu⟩ := hk.2 _ ht
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨ht,hu⟩⟩
  rw [← he]
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro x _
  apply Packing.bound
  constructor
  · exact fun _ ha _ hb => hk.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1
  exact fun _ ht => ⟨x,mem_singleton_self x,(mem_filter.mp ht).2⟩

end QGCT.Gap.PairTests
