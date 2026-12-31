module

public import QGCT.Gap.MycGap

/-!
# Universality for every finite simple graph with an edge

Represent each vertex by the ordered nonedges incident to it,
including its own loop. Every coordinate is used. Thus the graph
profile is realized on at most v²+3v+1 essential Boolean inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V : Type} (G : V → V → Prop)

abbrev Nonedge (G : V → V → Prop) := {p : V × V // ¬ G p.1 p.2}

def incident (v : V) : Set (Nonedge G) := {p | p.val.1 = v ∨ p.val.2 = v}

def representation (hr : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u) :
    Model G (Nonedge G) where
  support := incident G
  inhabited v := ⟨⟨(v,v),hr v⟩,Or.inl rfl⟩
  conflict u v := by
    rw [Set.disjoint_left]
    constructor
    · rintro h ⟨⟨i,j⟩,he⟩
      change (i = u ∨ j = u) → ¬(i = v ∨ j = v)
      rintro (rfl | rfl) (rfl | rfl)
      · exact hr _ h
      · exact he h
      · exact he (hs _ _ h)
      exact hr _ h
    intro h
    by_contra he
    exact h (a := ⟨(u,v),he⟩) (Or.inl rfl) (Or.inr rfl)

variable [Fintype V]

theorem universality (hr : ∀ u, ¬ G u u) (hs : ∀ u v, G u v → G v u)
    {u v : V} (h : G u v) :
    ∃ (n : ℕ) (f : BooleanFunction n),
      n ≤ Fintype.card V ^ 2 + 3 * Fintype.card V + 1 ∧
      SelfDual f ∧ FourCube.UsesEveryBit f ∧
      decrease (panel {f}) = 4 ∧ profileCost 2 {f} = 3 ∧ ReserveSafe f ∧
      ∀ N d : ℕ, invariantCost 2 {f} N + d ≤ 3*N ↔ Coloring G N d := by
  have : Nonempty V := ⟨u⟩
  let M := representation G hr hs
  have hc : M.Covered := fun i => ⟨_,Or.inl rfl⟩
  refine ⟨_,M.target,?_,M.target_dual,M.essential hc h,M.height h,M.ordinary h,
    M.reserve,fun _ _ => M.exact_cost⟩
  rw [arity_eq,pow_two,← Fintype.card_prod]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Fintype.card_le_of_injective (Subtype.val : Nonedge G → V × V) Subtype.val_injective) _) _

end QGCT.Gap.Slices.Colors
