module

public import QGCT.Gap.ArcWitness

/-!
# Two charges per target, with an exceptional first gate

The first charge records an output. The second records either
polarity of that output, and saturates at the first wire outside
the pure class. This second charge is paid in advance at every
gate adding a target.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc.Products

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {F : Finset (Finset (Fin n))} {A B : Finset (Fin n)} {i j : Fin n}
  {G : SimpleGraph (Fin n)}

open SimpleGraph

variable {g : BooleanFunction n}

def tags (F : Finset (Finset (Fin n))) (R : Finset (Fin n) → BooleanFunction n → Prop)
    (S : Pool n) := F.filter fun A => ∃ f ∈ S, R A f

variable {R : Finset (Fin n) → BooleanFunction n → Prop}

theorem mem_tags : A ∈ tags F R S ↔ A ∈ F ∧ ∃ f ∈ S, R A f := by simp [tags]

theorem tags_mono (F : Finset (Finset (Fin n))) (R : Finset (Fin n) → BooleanFunction n → Prop) :
    Monotone (tags F R) := by
  intro S T hs A ha
  obtain ⟨ha,f,hf,he⟩ := mem_tags.mp ha
  exact mem_tags.mpr ⟨ha,f,hs hf,he⟩

theorem tags_square (F : Finset (Finset (Fin n))) (R : Finset (Fin n) → BooleanFunction n → Prop)
    (S T : Pool n) :
    (tags F R (S ∪ T)).card + (tags F R (S ∩ T)).card ≤
      (tags F R S).card + (tags F R T).card := by
  rw [← card_union_add_card_inter (tags F R S) (tags F R T)]
  refine Nat.add_le_add (card_le_card ?_) (card_le_card (subset_inter
    (tags_mono _ _ Set.inter_subset_left) (tags_mono _ _ Set.inter_subset_right)))
  intro A ha
  obtain ⟨ha,f,hf,he⟩ := mem_tags.mp ha
  exact mem_union.mpr (hf.imp (fun h => mem_tags.mpr ⟨ha,f,h,he⟩)
    (fun h => mem_tags.mpr ⟨ha,f,h,he⟩))

theorem tags_fresh (ha : A ∈ tags F R (insert f S) \ tags F R S) :
    A ∈ F ∧ R A f ∧ A ∉ tags F R S := by
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  obtain ⟨hf,g,hg,he⟩ := mem_tags.mp ha
  rcases hg with rfl|hg
  · exact ⟨hf,he,hn⟩
  exact (hn (mem_tags.mpr ⟨hf,g,hg,he⟩)).elim

theorem tags_step (hh : ∀ A ∈ F, R A f → ∀ B ∈ F, R B f → A = B) :
    (tags F R (insert f S)).card ≤ (tags F R S).card + 1 := by
  have hu : (tags F R (insert f S) \ tags F R S).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨ha,he,_⟩ := tags_fresh ha
    obtain ⟨hb,hg,_⟩ := tags_fresh hb
    exact hh A ha he B hb hg
  rw [Nat.add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hu _)

theorem tags_saved (hh : ∀ A ∈ F, R A f → A ∈ tags F R S) :
    (tags F R (insert f S)).card ≤ (tags F R S).card := by
  apply card_le_card
  intro A ha
  by_contra hn
  obtain ⟨ha,he,_⟩ := tags_fresh (mem_sdiff.mpr ⟨ha,hn⟩)
  exact hn (hh A ha he)

def Done (A : Finset (Fin n)) (f : BooleanFunction n) := f = term A

def Held (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) (f : BooleanFunction n) :=
  f = term A ∨ f = positive A ∨ ¬Clean F f

def value (F : Finset (Finset (Fin n))) (S : Pool n) :=
  (tags F Done S).card + (tags F (Held F) S).card

theorem value_mono (F : Finset (Finset (Fin n))) : Monotone (value F) :=
  fun _ _ hs => Nat.add_le_add (card_le_card (tags_mono _ _ hs)) (card_le_card (tags_mono _ _ hs))

theorem value_square (F : Finset (Finset (Fin n))) (S T : Pool n) :
    value F (S ∪ T) + value F (S ∩ T) ≤ value F S + value F T := by
  unfold value
  linarith only [tags_square F Done S T,tags_square F (Held F) S T]

theorem value_full (F : Finset (Finset (Fin n))) : value F (goals F) = 2*F.card := by
  have he : tags F Done (goals F) = F := by
    ext A
    exact mem_tags.trans ⟨And.left,fun ha => ⟨ha,term A,⟨A,ha,rfl⟩,rfl⟩⟩
  have hh : tags F (Held F) (goals F) = F := by
    ext A
    exact mem_tags.trans ⟨And.left,fun ha => ⟨ha,term A,⟨A,ha,rfl⟩,.inl rfl⟩⟩
  rw [value,he,hh,two_mul]

theorem value_free (h : ∀ A ∈ F, 2 ≤ A.card) : value F (inputs n) = 0 := by
  have hn {A : Finset (Fin n)} (i : Fin n) : (fun x : BitString n => x i) ≠ term A := by
    intro he
    have hu := congrFun he (test n).base
    simp [test,term,positive] at hu
  have he : tags F Done (inputs n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro A ha
    obtain ⟨_,_,⟨i,rfl⟩,hd⟩ := mem_tags.mp ha
    exact hn i hd
  have hh : tags F (Held F) (inputs n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro A ha
    obtain ⟨ha,_,⟨i,rfl⟩,hd⟩ := mem_tags.mp ha
    rcases hd with hd|hd|hd
    · exact hn i hd
    · have hu : positive {i} = fun x => x i := by funext x; simp [positive]
      have hx := pos_injective n (hu.trans hd)
      have := h A ha
      rw [← hx,card_singleton] at this
      omega
    exact hd (clean_input _ _)
  rw [value,he,hh,card_empty,zero_add]

end QGCT.Gap.Library.Arc.Products
