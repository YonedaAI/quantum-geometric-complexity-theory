module

public import QGCT.Gap.SupportPrice

/-!
# Oriented coverage at a fixed input row

Visible coordinates have a common value at the base row.
A wire is charged on all visible changes if it either disagrees
with that value or uses a hidden coordinate. Other wires pay
only for changes above the least one.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Pointed

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Slices.Support (Uses)

variable {H : Set (Fin n)} {x : BitString n} {a : Bool} {g h : BooleanFunction n} {i j : Fin n}

def flip (x : BitString n) (i : Fin n) : BitString n := Function.update x i (!(x i))

def Hits (H : Set (Fin n)) (x : BitString n) (a : Bool) (f : BooleanFunction n) (i : Fin n) : Prop :=
  i ∉ H ∧ x i = a ∧ f (flip x i) ≠ f x

def Hidden (H : Set (Fin n)) (f : BooleanFunction n) :=
  ∃ i, i ∈ H ∧ Uses f i

def Mark (H : Set (Fin n)) (x : BitString n) (a : Bool) (f : BooleanFunction n) :=
  f x ≠ a ∧ Hidden H f ∧ ∃ i, Hits H x a f i

def Special (H : Set (Fin n)) (x : BitString n) (a : Bool) (f : BooleanFunction n) :=
  f x ≠ a ∨ Hidden H f

def Carries (H : Set (Fin n)) (x : BitString n) (a : Bool) (f : BooleanFunction n) (i : Fin n) :=
  Hits H x a f i ∧ (Special H x a f ∨ ∃ j < i, Hits H x a f j)

def covered (H : Set (Fin n)) (x : BitString n) (a : Bool) (S : Pool n) :=
  univ.filter fun i => ∃ f ∈ S, Carries H x a f i

def marked (H : Set (Fin n)) (x : BitString n) (a : Bool) (S : Pool n) :=
  S.toFinset.filter (Mark H x a)

theorem mem_covered : i ∈ covered H x a S ↔ ∃ f ∈ S, Carries H x a f i := by simp [covered]

theorem mem_marked : f ∈ marked H x a S ↔ f ∈ S ∧ Mark H x a f := by simp [marked]

theorem covered_mono (H : Set (Fin n)) (x : BitString n) (a : Bool) : Monotone (covered H x a) := by
  intro S T he i hi
  obtain ⟨f,hf,hu⟩ := mem_covered.mp hi
  exact mem_covered.mpr ⟨f,he hf,hu⟩

theorem marked_mono (H : Set (Fin n)) (x : BitString n) (a : Bool) : Monotone (marked H x a) :=
  fun _ _ he _ hf => mem_marked.mpr ((mem_marked.mp hf).imp_left fun h => he h)

theorem covered_square (H : Set (Fin n)) (x : BitString n) (a : Bool) (S T : Pool n) :
    (covered H x a (S ∪ T)).card + (covered H x a (S ∩ T)).card ≤
      (covered H x a S).card + (covered H x a T).card := by
  rw [← card_union_add_card_inter (covered H x a S) (covered H x a T)]
  refine Nat.add_le_add (card_le_card ?_) (card_le_card
    (subset_inter (covered_mono H x a (Set.inter_subset_left : S ∩ T ⊆ S)) (covered_mono H x a (Set.inter_subset_right : S ∩ T ⊆ T))))
  intro i hi
  obtain ⟨f,hf,hu⟩ := mem_covered.mp hi
  exact mem_union.mpr (hf.imp (fun h => mem_covered.mpr ⟨f,h,hu⟩)
    (fun h => mem_covered.mpr ⟨f,h,hu⟩))

theorem marked_square (H : Set (Fin n)) (x : BitString n) (a : Bool) (S T : Pool n) :
    (marked H x a (S ∪ T)).card + (marked H x a (S ∩ T)).card =
      (marked H x a S).card + (marked H x a T).card := by
  have hu : marked H x a (S ∪ T) = marked H x a S ∪ marked H x a T := by
    ext f; simp only [mem_marked,mem_union,Set.mem_union]; tauto
  have hi : marked H x a (S ∩ T) = marked H x a S ∩ marked H x a T := by
    ext f; simp only [mem_marked,mem_inter,Set.mem_inter_iff]; tauto
  rw [hu,hi,card_union_add_card_inter]

end QGCT.Gap.Library.Pointed
