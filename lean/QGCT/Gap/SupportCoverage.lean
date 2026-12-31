module

public import QGCT.Gap.LiftPool

/-!
# An ordered coverage price for binary gates

Each available function covers its essential coordinates except for
the least one. No input projection covers anything. Negation adds no
coverage. A binary gate adds at most one new coordinate because among
three increasing coordinates two must belong to a common parent.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Support

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

def Uses (f : BooleanFunction n) (i : Fin n) : Prop :=
  ∃ x, f (Function.update x i (!(x i))) ≠ f x

def support (f : BooleanFunction n) : Finset (Fin n) := univ.filter (Uses f)

def covered (S : Pool n) : Finset (Fin n) :=
  univ.filter fun i => ∃ f ∈ S, Uses f i ∧ ∃ j < i, Uses f j

@[simp] theorem mem_support : i ∈ support f ↔ Uses f i := by simp [support]

theorem mem_covered : i ∈ covered S ↔ ∃ f ∈ S, Uses f i ∧ ∃ j < i, Uses f j := by
  simp [covered]

theorem cover (hf : f ∈ S) (hj : Uses f j) (hi : Uses f i) (he : i < j) :
    j ∈ covered S := mem_covered.mpr ⟨f,hf,hj,i,he,hi⟩

theorem covered_mono : Monotone (covered (n := n)) := by
  intro S T he i hi
  obtain ⟨f,hf,hu⟩ := mem_covered.mp hi
  exact mem_covered.mpr ⟨f,he hf,hu⟩

theorem covered_submod (S T : Pool n) :
    (covered (S ∪ T)).card + (covered (S ∩ T)).card ≤ (covered S).card + (covered T).card := by
  rw [← card_union_add_card_inter (covered S) (covered T)]
  apply Nat.add_le_add (card_le_card _) (card_le_card _)
  · intro i hi
    obtain ⟨f,(hf | hf),hu⟩ := mem_covered.mp hi
    · exact mem_union_left _ (mem_covered.mpr ⟨f,hf,hu⟩)
    exact mem_union_right _ (mem_covered.mpr ⟨f,hf,hu⟩)
  exact subset_inter (covered_mono Set.inter_subset_left) (covered_mono Set.inter_subset_right)

theorem input_coord (h : Uses (fun x => x i) j) : i = j := by
  obtain ⟨x,hx⟩ := h
  by_contra he
  exact hx (Function.update_of_ne he _ _)

@[simp] theorem covered_inputs (n : ℕ) : covered (inputs n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨_,⟨a,rfl⟩,hu,i,hi,hv⟩ := mem_covered.mp hj
  exact hi.ne ((input_coord hv).symm.trans (input_coord hu))

theorem new_cover (hi : i ∈ covered (insert h S) \ covered S) :
    Uses h i ∧ (∃ j < i, Uses h j) ∧ i ∉ covered S := by
  obtain ⟨hh,he⟩ := mem_sdiff.mp hi
  obtain ⟨g,hg,hu⟩ := mem_covered.mp hh
  rcases hg with rfl | hg
  · exact ⟨hu.1,hu.2,he⟩
  exact (he (mem_covered.mpr ⟨g,hg,hu⟩)).elim

theorem binary_step (hf : f ∈ S) (hg : g ∈ S) (hs : ∀ i, Uses h i → Uses f i ∨ Uses g i) :
    (covered (insert h S)).card ≤ (covered S).card + 1 := by
  have hu {i j : Fin n} (he : i < j) (hi : i ∈ covered (insert h S) \ covered S)
      (hj : j ∈ covered (insert h S) \ covered S) : False := by
    obtain ⟨ui,⟨k,hk,uk⟩,ni⟩ := new_cover hi
    obtain ⟨uj,_,nj⟩ := new_cover hj
    rcases hs i ui with fi | gi
    · rcases hs k uk with fk | gk
      · exact ni (cover hf fi fk hk)
      rcases hs j uj with fj | gj
      · exact nj (cover hf fj fi he)
      exact nj (cover hg gj gk (hk.trans he))
    rcases hs k uk with fk | gk
    · rcases hs j uj with fj | gj
      · exact nj (cover hf fj fk (hk.trans he))
      exact nj (cover hg gj gi he)
    exact ni (cover hg gi gk hk)
  have hl : (covered (insert h S) \ covered S).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with he | he | he
    · exact (hu he hi hj).elim
    · exact he
    exact (hu he hj hi).elim
  rw [add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hl _)

theorem unary_step (hf : f ∈ S) (hs : ∀ i, Uses h i → Uses f i) :
    (covered (insert h S)).card ≤ (covered S).card := by
  apply card_le_card
  intro i hi
  by_contra he
  obtain ⟨hu,⟨j,hj,hv⟩,_⟩ := new_cover (mem_sdiff.mpr ⟨hi,he⟩)
  exact he (cover hf (hs _ hu) (hs _ hv) hj)

theorem constant_step (S : Pool n) (a : Bool) :
    (covered (insert (fun _ => a) S)).card ≤ (covered S).card := by
  apply card_le_card
  intro i hi
  by_contra he
  obtain ⟨⟨_,hu⟩,_⟩ := new_cover (mem_sdiff.mpr ⟨hi,he⟩)
  exact hu rfl

end QGCT.Gap.Slices.Support
