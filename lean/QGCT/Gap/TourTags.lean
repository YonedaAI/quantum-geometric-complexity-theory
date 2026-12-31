module

public import QGCT.Gap.ArcForest

/-!
# An integral coverage certificate for shared Boolean gates

Each gate may expose a single new label. We separate two
families of labels when a designated output can never expose
a label of the first kind.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin n}

variable {ι : Type} [Fintype ι] {R : ι → BooleanFunction n → Prop} {u : ι}

def tags (R : ι → BooleanFunction n → Prop) (S : Pool n) :=
  univ.filter fun i => ∃ f ∈ S, R i f

@[simp] theorem mem_tags : u ∈ tags R S ↔ ∃ f ∈ S, R u f := by simp [tags]

theorem tags_mono (R : ι → BooleanFunction n → Prop) : Monotone (tags R) := by
  intro S T hs i hi
  obtain ⟨f,hf,he⟩ := mem_tags.mp hi
  exact mem_tags.mpr ⟨f,hs hf,he⟩

theorem tags_free (hh : ∀ i, ∀ f ∈ inputs n, ¬R i f) : tags R (inputs n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨f,hf,he⟩ := mem_tags.mp hi
  exact hh i f hf he

theorem tags_square (R : ι → BooleanFunction n → Prop) (S T : Pool n) :
    (tags R (S ∪ T)).card + (tags R (S ∩ T)).card ≤ (tags R S).card + (tags R T).card := by
  rw [← card_union_add_card_inter (tags R S) (tags R T)]
  refine Nat.add_le_add (card_le_card ?_) (card_le_card (subset_inter
    (tags_mono _ Set.inter_subset_left) (tags_mono _ Set.inter_subset_right)))
  intro i hi
  obtain ⟨f,hf,he⟩ := mem_tags.mp hi
  exact mem_union.mpr (hf.imp (fun h => mem_tags.mpr ⟨f,h,he⟩) (fun h => mem_tags.mpr ⟨f,h,he⟩))

theorem tags_fresh (hu : u ∈ tags R (insert f S) \ tags R S) : R u f ∧ u ∉ tags R S := by
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  obtain ⟨g,hg,he⟩ := mem_tags.mp hu
  rcases hg with rfl|hg
  · exact ⟨he,hn⟩
  exact (hn (mem_tags.mpr ⟨g,hg,he⟩)).elim

theorem tags_step (hh : ∀ i, R i f → i ∉ tags R S → ∀ j, R j f → j ∉ tags R S → i = j) :
    (tags R (insert f S)).card ≤ (tags R S).card + 1 := by
  have hu : (tags R (insert f S) \ tags R S).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨he,hf⟩ := tags_fresh hi
    obtain ⟨hg,hk⟩ := tags_fresh hj
    exact hh i he hf j hg hk
  rw [Nat.add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hu _)

theorem tags_saved (hh : ∀ i, R i f → i ∈ tags R S) :
    (tags R (insert f S)).card ≤ (tags R S).card := by
  apply card_le_card
  intro i hi
  by_contra hn
  exact hn (hh _ (tags_fresh (mem_sdiff.mpr ⟨hi,hn⟩)).1)

def target (S : Pool n) (f g : BooleanFunction n) := f ∈ S ∧ f = g

theorem target_step (S T : Pool n) (f : BooleanFunction n) :
    (tags (target S) (insert f T)).card ≤ (tags (target S) T).card + 1 :=
  tags_step fun _ hi _ _ hj _ => hi.2.trans hj.2.symm

theorem target_saved (hf : f ∉ S) :
    (tags (target S) (insert f T)).card ≤ (tags (target S) T).card :=
  tags_saved fun _ hi => (hf (hi.2 ▸ hi.1)).elim

theorem target_full (S : Pool n) : (tags (target S) S).card = Nat.card S := by
  have he : tags (target S) S = S.toFinset := by
    ext f
    rw [mem_tags,Set.mem_toFinset]
    exact ⟨fun ⟨_,_,hf,_⟩ => hf,fun hf => ⟨f,hf,hf,rfl⟩⟩
  rw [he,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card']

end QGCT.Gap.Library.Tournament
