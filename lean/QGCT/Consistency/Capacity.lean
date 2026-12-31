module

public import QGCT.Consistency.Chains

/-!
# Capacity outside the dedicated paths

Each selected coordinate has a distinct signed terminal exit.
None can feed a two-gate path, by the four corners for different
coordinates and by the unique-reader cut for the same coordinate.
Consequently these paths occupy at most the gate count left
after reserving one gate per unobserved exit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning.Observer

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}

variable {O : Finset (Bit n)} {T : Finset (Node n)}


theorem Exits.capacity {E : Finset (Bit n)} (he : Exits f A D O E)
    (hn : ∀ v ∈ E, ∀ g ∈ T, v ∉ g.args) :
    A.card ≤ (D \ T).card + O.card := by
  have h (v) (hv : v ∈ E \ O) : 2 ≤ (reads (D \ T) v).card := by
    obtain ⟨hv,ho⟩ := mem_sdiff.mp hv
    refine ((he.terminal v hv).resolve_left ho).trans (card_le_card ?_)
    intro g hg
    obtain ⟨hg,hu⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,fun ht => hn v hv g ht hu⟩,hu⟩
  have h := (sum_le_sum h).trans (total (E \ O) (D \ T))
  rw [sum_const,smul_eq_mul] at h
  have := card_le_card (show E ⊆ (E \ O) ∪ O from fun v hv =>
    mem_union.mpr ((em (v ∈ O)).symm.imp_left fun hn => mem_sdiff.mpr ⟨hv,hn⟩))
  have := this.trans (card_union_le _ _)
  rw [he.card] at this
  omega

theorem exceptional (hd : Core D O) (hs' : Sees O f) (hp : Rich f A)
    (hn : 2 ≤ A.card) (hb : B ⊆ A)
    (G H : Fin n → Node n) (h : ∀ i ∈ B, Chain D O f i (G i) (H i)) :
    A.card + 2*B.card ≤ D.card+O.card := by
  let S := B.image G ∪ B.image H
  have hr (i) (hi : i ∈ B) (j) (hj : j ∈ B) (hne : i ≠ j) :=
    hp i (hb hi) j (hb hj) hne
  have hg : Set.InjOn G ↑B := by
    intro i hi j hj he
    exact of_not_not (fun hn =>
      (hr i hi j hj hn).cross.distinct (h i hi).sign (h j hj).sign (congrArg Node.out he))
  have he : Set.InjOn (Node.out ∘ H) ↑B := by
    intro i hi j hj he
    exact of_not_not (fun hn =>
      (hr i hi j hj hn).cross.distinct (h i hi).sign' (h j hj).sign' he)
  have hh : Set.InjOn H ↑B := by
    intro i hi j hj h
    exact he hi hj (congrArg Node.out h)
  have hsep : Disjoint (B.image G) (B.image H) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hw
    by_cases hn : i = j
    · subst j
      have hz := (h i hi).follows
      rw [hj'] at hz
      exact hd.new (h i hi).first hz
    exact (hr i hi j hj hn).cross.distinct (h i hi).sign (h j hj).sign'
      (congrArg Node.out hj'.symm)
  have hs : S ⊆ D := union_subset (image_subset_iff.mpr (fun i hi => (h i hi).first))
    (image_subset_iff.mpr (fun i hi => (h i hi).second))
  have hc : S.card = B.card+B.card := by
    unfold S
    rw [card_union_of_disjoint hsep,card_image_of_injOn hg,card_image_of_injOn hh]

  obtain ⟨E,hE⟩ := exits hd.live hs' hp.pairs hn
  have hv (v) (hv : v ∈ E) (i) (hi : i ∈ B) :
      v ∉ (G i).args ∧ v ∉ (H i).args := by
    obtain ⟨j,hj,hv'⟩ := hE.signed v hv
    by_cases he : i = j
    · subst j
      exact (h i hi).avoid hd hs' hv' (hE.terminal v hv) (hp.pairs.alive hn hj)
    have hu := hp i (hb hi) j hj he
    exact ⟨hu.not_arg (h i hi).sign hv',hu.not_arg (h i hi).sign' hv'⟩
  have hu : A.card ≤ (D \ S).card + O.card := by
    apply hE.capacity
    intro v hv' g hg
    rcases mem_union.mp hg with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (hv _ hv' i hi).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (hv _ hv' i hi).2
  have := card_sdiff_add_card_eq_card hs
  omega

end QGCT.Consistency.Pruning.Observer
