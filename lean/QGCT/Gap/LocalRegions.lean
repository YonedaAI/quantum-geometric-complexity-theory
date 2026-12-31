module

public import QGCT.Gap.LocalSampling

/-!
# Coverage at two global support thresholds

The r-th region contains the coordinates used by wires with at
least r essential coordinates. A gate can enlarge the region only
through a parent still below the threshold, and only if the union
of the parent supports reaches it.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.LocalCoverage

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {n r : ℕ} {S T : Pool n} {f g h : BooleanFunction n} {i : Fin n}

def region (r : ℕ) (S : Pool n) :=
  univ.filter fun i => ∃ f ∈ S, r ≤ (support f).card ∧ Uses f i

theorem mem_region : i ∈ region r S ↔ ∃ f ∈ S, r ≤ (support f).card ∧ Uses f i := by
  simp [region]

theorem region_mono (r : ℕ) : Monotone (region (n := n) r) := by
  intro S T h i hi
  obtain ⟨f,hf,hu⟩ := mem_region.mp hi
  exact mem_region.mpr ⟨f,h hf,hu⟩

theorem region_submod (r : ℕ) (S T : Pool n) :
    (region r (S ∪ T)).card + (region r (S ∩ T)).card ≤
      (region r S).card + (region r T).card := by
  rw [← card_union_add_card_inter (region r S) (region r T)]
  apply Nat.add_le_add (card_le_card _) (card_le_card _)
  · intro i hi
    obtain ⟨f,(hf | hf),hu⟩ := mem_region.mp hi
    · exact mem_union_left _ (mem_region.mpr ⟨f,hf,hu⟩)
    exact mem_union_right _ (mem_region.mpr ⟨f,hf,hu⟩)
  exact subset_inter (region_mono r Set.inter_subset_left) (region_mono r Set.inter_subset_right)

@[simp] theorem region_free (n : ℕ) (hr : 2 ≤ r) : region r (inputs n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨_,⟨a,rfl⟩,hu,_⟩ := mem_region.mp hi
  have hl : (support (fun x => x a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact (input_coord (mem_support.mp hi)).symm.trans (input_coord (mem_support.mp hj))
  exact (not_le_of_gt (by omega : 1 < r)) (hu.trans hl)

theorem region_const (r : ℕ) (S : Pool n) (a : Bool) :
    (region r (insert (fun _ => a) S)).card ≤ (region r S).card := by
  apply card_le_card
  intro i hi
  obtain ⟨g,(rfl | hg),hu,hv⟩ := mem_region.mp hi
  · obtain ⟨_,hh⟩ := hv
    exact (hh rfl).elim
  exact mem_region.mpr ⟨g,hg,hu,hv⟩

theorem region_neg (r : ℕ) (hf : f ∈ S) :
    (region r (insert (fun x => !(f x)) S)).card ≤ (region r S).card := by
  have hs : support (fun x => !(f x)) ⊆ support f :=
    fun _ hi => mem_support.mpr (uses_neg (mem_support.mp hi))
  apply card_le_card
  intro i hi
  obtain ⟨g,(rfl | hg),hu,hv⟩ := mem_region.mp hi
  · exact mem_region.mpr ⟨f,hf,hu.trans (card_le_card hs),uses_neg hv⟩
  exact mem_region.mpr ⟨g,hg,hu,hv⟩

def remaining (r : ℕ) (f : BooleanFunction n) :=
  if (support f).card < r then support f else ∅

def increment (r : ℕ) (f g : BooleanFunction n) :=
  if r ≤ (support f ∪ support g).card then (remaining r f).card + (remaining r g).card else 0

theorem increment_comm (r : ℕ) (f g : BooleanFunction n) : increment r f g = increment r g f := by
  rw [increment,increment,union_comm,add_comm]

theorem remaining_of_missing (hf : f ∈ S) (hi : Uses f i) (hu : i ∉ region r S) :
    i ∈ remaining r f := by
  have hh : (support f).card < r := lt_of_not_ge fun he => hu (mem_region.mpr ⟨f,hf,he,hi⟩)
  simp only [remaining,hh,ite_true,mem_support,hi]

theorem region_step (r : ℕ) (hf : f ∈ S) (hg : g ∈ S)
    (hs : ∀ i, Uses h i → Uses f i ∨ Uses g i) :
    (region r (insert h S)).card ≤ (region r S).card + increment r f g := by
  have hh : support h ⊆ support f ∪ support g := by
    intro i hi
    rw [mem_union,mem_support,mem_support]
    exact hs _ (mem_support.mp hi)
  have hu : (region r (insert h S) \ region r S).card ≤ increment r f g := by
    rw [increment]
    split
    · apply le_trans _ (card_union_le (remaining r f) (remaining r g))
      apply card_le_card
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      obtain ⟨v,(rfl | hv),hl,ht⟩ := mem_region.mp hi
      · exact mem_union.mpr ((hs i ht).imp
          (fun he => remaining_of_missing hf he hn) (fun he => remaining_of_missing hg he hn))
      exact (hn (mem_region.mpr ⟨v,hv,hl,ht⟩)).elim
    rename_i he
    apply Nat.le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨v,(rfl | hv),hl,ht⟩ := mem_region.mp hi
    · exact he (hl.trans (card_le_card hh))
    exact hn (mem_region.mpr ⟨v,hv,hl,ht⟩)
  rw [add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hu _)

end QGCT.Gap.Slices.LocalCoverage
