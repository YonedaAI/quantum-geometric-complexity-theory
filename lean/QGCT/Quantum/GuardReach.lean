module

public import QGCT.Quantum.GuardMasks

/-!
# Retaining ordinary paths between the surviving signals

Treat each mask output as a new source and suppress its incoming
edges. Retain all ordinary ancestors of a small set of anchors. The
ordinary descendants of a discarded gate have low weight and there
are fewer than k² of them.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart.Masks

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Chart C A} (R : D.Masks k)

open Classical

def marked := univ.image R.marker

lemma marker_mem (i : ↥(D.labels k)) : R.marker i ∈ R.marked :=
  mem_image_of_mem _ (mem_univ _)

lemma marker_live (i : ↥(D.labels k)) : R.marker i ∈ D.live := (mem_filter.mp (R.reader i)).1

lemma marked_card : R.marked.card = (D.labels k).card := by
  rw [marked,card_image_of_injective _ R.unique]
  simp

def step (g h : Fin C.size) : Prop :=
  h ∈ D.readers (.gate g) ∧ h ∉ R.marked

abbrev path := Relation.ReflTransGen R.step

def reach (g : Fin C.size) := univ.filter fun h => R.path g h

def keep (A : Finset (Fin C.size)) := univ.filter fun g => ∃ h ∈ A, R.path g h

variable {g h t : Fin C.size}

lemma step_info (hs : R.step g h) : g ∈ D.live ∧ g < h ∧ h ∈ D.live := by
  obtain ⟨ht,hw⟩ := mem_filter.mp hs.1
  have he := D.prior _ _ hw
  exact ⟨he.1,he.2,ht⟩

lemma path_live (hg : g ∈ D.live) (hp : R.path g h) : h ∈ D.live := by
  induction hp with
  | refl => exact hg
  | tail _ hs _ => exact (R.step_info hs).2.2

lemma keep_earlier {Z : Finset (Fin C.size)} (hh : h ∈ R.keep Z)
    (hp : R.path g h) : g ∈ R.keep Z := by
  obtain ⟨t,ht,hr⟩ := (mem_filter.mp hh).2
  exact mem_filter.mpr ⟨mem_univ _,t,ht,hp.trans hr⟩

lemma kept {Z : Finset (Fin C.size)} (hg : g ∈ Z) : g ∈ R.keep Z :=
  mem_filter.mpr ⟨mem_univ _,g,hg,.refl⟩

structure Anchor where
  points : Finset (Fin C.size)
  live : points ⊆ D.live
  output : D.out ∈ points
  heavy : D.heavy k ⊆ points
  cost : k*points.card ≤ 6*C.size+k
  sparse : ∀ g ∈ D.live, g ∉ R.keep points → (R.reach g).card < k*k

theorem anchor (hk : 0 < k) : Nonempty R.Anchor := by
  obtain ⟨T,L,hc,hs⟩ := Scope.sparse_cover R.reach hk
  let Z := insert D.out (D.heavy k ∪ ((T ∪ L) ∩ D.live))
  have hl : Z ⊆ D.live := insert_subset D.keep
    (union_subset (filter_subset _ _) inter_subset_right)
  have hin : (T ∪ L) ∩ D.live ⊆ Z :=
    fun _ h => mem_insert_of_mem (mem_union_right _ h)
  refine ⟨⟨Z,hl,mem_insert_self _ _,fun _ h => mem_insert_of_mem (mem_union_left _ h),?_,?_⟩⟩
  · rw [Fintype.card_fin] at hc
    have hle : Z.card ≤ (D.heavy k).card + (T.card+L.card) + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact (card_union_le _ _).trans (Nat.add_le_add_left
        ((card_le_card inter_subset_left).trans (card_union_le _ _)) _)
    have hz := Nat.mul_le_mul_left k hle
    have he := D.cost_bound k
    rw [Nat.mul_add] at he
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hz
    omega
  intro g hg hn
  apply hs g (fun h => hn (R.kept (hin (mem_inter.mpr ⟨mem_union_right _ h,hg⟩))))
  refine disjoint_left.mpr ?_
  intro t hr ht
  have hp := (mem_filter.mp hr).2
  have h := hin (mem_inter.mpr ⟨mem_union_left _ ht,R.path_live hg hp⟩)
  exact hn (R.keep_earlier (R.kept h) hp)

end QGCT.Quantum.Guard.Chart.Masks
