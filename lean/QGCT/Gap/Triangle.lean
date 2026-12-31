module

public import QGCT.Gap.Gates

/-!
# A two-copy saving on a triangle of three-way disjunctions

The first two helpers each compute two of the three target disjunctions.
After one free exchange, the union has all targets and the intersection
has their overlap. The third helper fills both gaps in that intersection.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n : ℕ} {z a b c : BooleanFunction n} {S : Pool n}

def triple (z a b : BooleanFunction n) := joinBit (joinBit z a) b

theorem triple_swap (z a b : BooleanFunction n) : triple z a b = triple z b a := by
  funext x
  simp only [triple, joinBit]
  cases z x <;> cases a x <;> cases b x <;> rfl

def triangle (z a b c : BooleanFunction n) : Pool n :=
  {triple z b c, triple z a c, triple z a b}

theorem wedge (S : Pool n) (hz : z ∈ inputs n) (ha : a ∈ inputs n)
    (hb : b ∈ inputs n) (hc : c ∈ inputs n) :
    Build S (insert (triple z a b) (insert (triple z a c) S)) 3 := by
  have h₁ := build_or (S := S) (f := z) (g := a) (Or.inr hz) (Or.inr ha)
  have h₂ := build_or (S := insert (joinBit z a) S) (f := joinBit z a) (g := c)
    (Or.inl (Set.mem_insert _ _)) (Or.inr hc)
  have h₃ := build_or (S := insert (triple z a c) (insert (joinBit z a) S))
    (f := joinBit z a) (g := b) (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (Or.inr hb)
  exact ((h₁.thenBuild h₂).thenBuild h₃).keep (Set.insert_subset_insert
    (Set.insert_subset_insert (Set.subset_insert _ _)))

theorem triangle_build (hz : z ∈ inputs n) (ha : a ∈ inputs n)
    (hb : b ∈ inputs n) (hc : c ∈ inputs n) :
    Build ∅ (triangle z a b c) 5 := by
  let A : Pool n := {triple z a c, triple z a b}
  have h₁ : Build ∅ A 3 := by simpa [A] using wedge ∅ hz ha hc hb
  have h₂ := build_or (S := A) (f := z) (g := b) (Or.inr hz) (Or.inr hb)
  have h₃ := build_or (S := insert (joinBit z b) A) (f := joinBit z b) (g := c)
    (Or.inl (Set.mem_insert _ _)) (Or.inr hc)
  exact ((h₁.thenBuild h₂).thenBuild h₃).keep (Set.insert_subset_insert (Set.subset_insert _ _))

theorem triangle_pair (hz : z ∈ inputs n) (ha : a ∈ inputs n)
    (hb : b ∈ inputs n) (hc : c ∈ inputs n) :
    Run (rules n) (2 • {∅}) (2 • {ready (triangle z a b c)}) 9 := by
  let A : Pool n := {triple z a c, triple z a b}
  let B : Pool n := {triple z b c, triple z a b}
  have h₁ : Build ∅ A 3 := by simpa [A] using wedge ∅ hz ha hc hb
  have h₂ : Build ∅ B 3 := by
    have h := wedge ∅ hz hb hc ha
    rw [triple_swap z b a] at h
    simpa [B] using h
  have h₃ := wedge (A ∩ B) hz hc hb ha
  rw [triple_swap z c b, triple_swap z c a] at h₃
  refine pair_exchange h₁ h₂ ?_ (h₃.keep ?_)
  · ext x
    simp only [A, B, triangle, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · apply Set.insert_subset_insert
    apply Set.insert_subset_insert
    simp [A, B]

theorem triangle_cost_pair (hz : z ∈ inputs n) (ha : a ∈ inputs n)
    (hb : b ∈ inputs n) (hc : c ∈ inputs n) :
    batchCost (triangle z a b c) 2 ≤ 9 :=
  finish_pair (triangle_pair hz ha hb hc) (a := 0) (.refl _)

end QGCT.Gap
