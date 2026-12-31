module

public import QGCT.Generation.Shape

/-!
# Exact cost of spanning the whole operator algebra

Pay once for a mark and for the two most expensive distinct
displacements. Equivalently, pay for every off-diagonal cell.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

namespace Table

variable {G W : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq W] (T : Table G W)
variable {α : Type*} (D : Travel G α) (b : ℕ)

theorem threshold (d : ℕ) :
    T.lab D b d = ⊤ ↔ ∀ i j : G, i ≠ j → D.dist i + b + D.dist j ≤ d := by
  rw [same]
  constructor
  · intro ht i j hij
    by_contra! h
    have he := T.blind D b h ((Submodule.eq_top_iff'.mp ht) (T.cell i j))
    simp [T.entry,hij] at he
  intro h
  have hu (i : G) : D.dist i ≤ d := by
    by_cases hi : i = 0
    · rw [hi,D.zero]
      exact Nat.zero_le d
    have := h i 0 hi
    omega
  have hm (i : G) : T.flow i ∈ T.room D b d := expand (hu _) (T.reach D b i)
  apply T.full
  intro i j
  by_cases hl : D.dist i + b + D.dist j ≤ d
  · exact expand hl (T.available D b i j)
  have he : j = i := by by_contra hn; exact hl (h _ _ (Ne.symm hn))
  subst j
  apply T.corner _ hm
  intro a ha
  have ha' := h a i ha
  have hn : i+i-a ≠ i := by
    intro he
    apply ha
    have hh := sub_eq_iff_eq_add.mp he
    exact (add_left_cancel hh).symm
  have hn' := h (i+i-a) i hn
  exact expand (by omega : D.dist a + b + D.dist (i+i-a) ≤ d) (T.available _ _ _ _)

theorem exact_price (p q : G) (hpq : p ≠ q)
    (h : ∀ i j : G, i ≠ j → D.dist i + D.dist j ≤ D.dist p + D.dist q) :
    IsLeast {d | T.lab D b d = ⊤} (D.dist p + b + D.dist q) := by
  constructor
  · rw [Set.mem_ofPred,T.threshold]
    intro i j hij
    have := h i j hij
    omega
  intro d hd
  exact (T.threshold D b d).mp hd p q hpq

end Table
end QGCT.Generation
