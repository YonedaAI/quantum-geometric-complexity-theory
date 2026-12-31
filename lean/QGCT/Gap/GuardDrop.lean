module

public import QGCT.Gap.GuardPacking

/-!
# Simultaneous charges for vanished outputs and residual variation

Keep every old constant output. Every nonconstant wire
made constant by the restriction is free to discard and
earns a separate credit unless it was an input. A further
credit records whether any surviving signal distinguishes
two specified rows agreeing on the surviving inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Drop

variable {ρ : BitString r → BitString n} {a b : BitString n}
  {S V : Pool n} {x y : Wire n} {j : Option (Wire n)}


def kept (ρ : BitString r → BitString n) (S : Pool n) : Pool r :=
  {u | ∃ f ∈ S, (¬Flat ρ f ∨ Static f) ∧ f ∘ ρ = u}

def earned (ρ : BitString r → BitString n) (a b : BitString n)
    (f : Wire n) : Option (Wire n) → Prop
  | none => ¬Flat ρ f ∧ f a ≠ f b
  | some w => f = w ∧ Flat ρ f ∧ ¬Static f ∧ f ∉ base n

def credits (ρ : BitString r → BitString n) (a b : BitString n) (S : Pool n) :
    Finset (Option (Wire n)) := univ.filter (fun j => ∃ f ∈ S, earned ρ a b f j)

def Agree (ρ : BitString r → BitString n) (a b : BitString n) :=
  ∀ i, ¬Flat ρ (source i) → a i = b i

theorem mem_credits : j ∈ credits ρ a b S ↔ ∃ f ∈ S, earned ρ a b f j := by simp [credits]

theorem kept_mono (ρ : BitString r → BitString n) : Monotone (kept ρ) := by
  rintro _ _ h _ ⟨w,hw,hu⟩
  exact ⟨w,h hw,hu⟩

theorem credits_mono (ρ : BitString r → BitString n) (a b : BitString n) :
    Monotone (credits ρ a b) := by
  intro S V h j hj
  obtain ⟨f,hf,he⟩ := mem_credits.mp hj
  exact mem_credits.mpr ⟨f,h hf,he⟩

theorem kept_union (ρ : BitString r → BitString n) (S V : Pool n) :
    kept ρ (S ∪ V) = kept ρ S ∪ kept ρ V := by
  apply Set.Subset.antisymm _ (Set.union_subset
    (kept_mono _ Set.subset_union_left) (kept_mono _ Set.subset_union_right))
  rintro _ ⟨f,hf|hf,hu⟩
  · exact Or.inl ⟨f,hf,hu⟩
  exact Or.inr ⟨f,hf,hu⟩

theorem square (ρ : BitString r → BitString n) (a b : BitString n) (S V : Pool n) :
    (credits ρ a b (S ∪ V)).card + (credits ρ a b (S ∩ V)).card ≤
      (credits ρ a b S).card + (credits ρ a b V).card := by
  rw [← card_union_add_card_inter (credits ρ a b S) (credits ρ a b V)]
  apply Nat.add_le_add (card_le_card _) (card_le_card _)
  · intro j hj
    obtain ⟨f,hf|hf,he⟩ := mem_credits.mp hj
    · exact mem_union_left _ (mem_credits.mpr ⟨f,hf,he⟩)
    exact mem_union_right _ (mem_credits.mpr ⟨f,hf,he⟩)
  exact subset_inter (credits_mono _ _ _ Set.inter_subset_left)
    (credits_mono _ _ _ Set.inter_subset_right)

@[simp] theorem kept_empty (ρ : BitString r → BitString n) : kept ρ ∅ = ∅ := by
  ext; simp [kept]

@[simp] theorem credits_empty (ρ : BitString r → BitString n) (a b : BitString n) :
    credits ρ a b ∅ = ∅ := by ext; simp [mem_credits]

theorem kept_inputs (h : Minor ρ) : kept ρ (inputs n) ⊆ inputs r := by
  rintro _ ⟨_,⟨i,rfl⟩,hi,rfl⟩
  obtain ⟨j,hj⟩ := (h i).resolve_left (hi.resolve_right (primary_varies i))
  exact ⟨j,hj.symm⟩

theorem credits_inputs (h : Agree ρ a b) : credits ρ a b (inputs n) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨_,⟨i,rfl⟩,he⟩ := mem_credits.mp hj
  cases j with
  | none => exact he.2 (h _ he.1)
  | some w => exact he.2.2.2 (mem_base.mpr ⟨i,rfl⟩)

theorem one_credit (ρ : BitString r → BitString n) (a b : BitString n)
    (S : Pool n) (f : Wire n) :
    (credits ρ a b (insert f S)).card ≤ (credits ρ a b S).card + 1 := by
  refine (card_le_card (t:=insert (if Flat ρ f then some f else none)
    (credits ρ a b S)) ?_).trans (card_insert_le _ _)
  intro j hj
  obtain ⟨z,hz,he⟩ := mem_credits.mp hj
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · apply mem_insert.mpr
    left
    cases j with
    | none => exact (ite_eq_right he.1).symm
    | some w => rw [ite_eq_left he.2.1,he.1]
  exact mem_insert_of_mem (mem_credits.mpr ⟨_,hz,he⟩)

end Drop

end QGCT.Gap.PairTests.Isolation.Guard
