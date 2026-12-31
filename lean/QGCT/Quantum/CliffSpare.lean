module

public import QGCT.Quantum.CliffShelter

/-!
# A proper nonempty color class requires a further paid site
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {S T : Finset (Fin n)} {U V L M : Finset (Fin C.size)} {B : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Shade

variable (a : D.Shade k P X Y T U V F S b L M B)

include a

/-- A proper color cannot pay for exactly its direct labels, its sites
and its immediate direct exits. Such payment would leave a closed region
that can be discarded by a reverse assignment. -/
theorem spare (he : S.Nonempty) (hs : S.card ≤ 5) :
    B.card + M.card + 2 ≤ 2*S.card := by
  by_contra! h
  have hn : (B ∩ D.marks S).card = 0 := by
    by_contra e
    obtain ⟨g,hg⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
    have hL : distant D P Y S b U V M B ⊆ Quad.extra D P Y S b M B := filter_subset _ _
    have := (a.two_paid hg).trans (card_le_card hL)
    have := a.account he
    have := a.overlap
    omega
  have h₁ := a.cost
  have h₂ := a.cap he
  have hp : D.paid (8*P) Y S b ⊆ D.marks S ∪ B ∪ M :=
    (eq_of_subset_of_card_le a.fees (by omega)).ge
  have hc : ∀ g ∈ L ∪ M, D.exits g ⊆ B ∪ (L ∪ M) := fun _ hg => a.closes_at_cost hp hg
  have ht := a.enough_slots hc
  have hu := a.card_bound
  have hv := a.upper he
  apply a.unique_at_cost hp
  refine a.repeated (union_subset_union a.leaves a.sites) hc a.outer
    (a.boundary_nonempty he hc) (by omega) (Or.inr ⟨a.exclusive hn,?_⟩)
  rw [card_union_of_disjoint (a.disjoint.mono a.leaves a.sites)]
  omega

lemma uniform (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (hs : S.card = 6) (hm : M.card = 5) :
    D.Uniform k P X Y T b U V F := by
  have ht := eq_of_subset_of_card_le a.chosen (by rw [hs,a.size])
  have hv := eq_of_subset_of_card_le a.sites (by rw [hm,a.five])
  subst S M
  refine ⟨⟨a.toHalo,le_rfl,card_pos.mp (by omega),fun _ h =>
    a.priced _ (mem_union_right _ h)⟩,?_,hr,hk,hP⟩
  intro i hi
  obtain ⟨g,hg,he⟩ := a.polarity _ hi
  exact ⟨_,a.leaves hg,he⟩

lemma full_boundary (hm : M.card = 5) : F = B := by
  have hv := eq_of_subset_of_card_le a.sites (by rw [hm,a.five])
  refine Subset.antisymm ?_ a.outer
  intro g hg
  obtain ⟨q,hq,he⟩ := a.from_inside hg
  exact (mem_union.mp (a.after _ (mem_union_right _ (hv.symm ▸ hq)) he)).resolve_right
    fun h => a.below_clear ((mem_union.mp h).resolve_left (a.outside_inputs hg)) (a.fresh hg)

theorem full (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (hex : D.ExcludesUniform k P X Y) (hs : S.card = 6) (hm : M.card = 5) : F.card ≤ 3 := by
  by_contra! h₃
  have h := a.uniform hr hk hP hs hm
  have h₁ := a.full_boundary hm
  have h₂ := a.upper (card_pos.mp (by omega))
  rw [← h₁] at h₂
  exact hex h (by rw [a.size];omega) (Or.inr a.returns)
    (a.repeated le_rfl (fun _ h => a.interior_exits h) le_rfl
      (card_pos.mp (by omega)) (by omega) (Or.inl (by rw [a.gates];omega)))

end Shade

end QGCT.Quantum.Residual.Frame
