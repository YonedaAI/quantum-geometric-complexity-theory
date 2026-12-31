module

public import QGCT.Cycles.Rank

/-!
# A phase certificate and one visible Boolean mark per coordinate
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

variable {α I J L : Type*} {p t : ℕ}

/-- A certificate for equal-length cycles. The coordinates of the two maps
are successive phases while the matching permutation runs backwards. -/
structure PhaseCycle (F G : I → J) (p : ℕ) where
  move : Equiv.Perm I
  link : ∀ i, F i = G (move i)
  height : J → ℕ
  step : ∀ i, height (F i)<p ∧ height (G i)=(height (F i)+1)%p ∧ (move^p) i=i

/-- The always visible labels and both families of marks are fixed before
a set of visible coordinates is chosen. -/
structure BinaryPool (α I J : Type*) where
  F : I → J
  G : I → J
  left : α → I → Bool
  right : α → I → Bool

namespace BinaryPool

variable (P : BinaryPool α I J)

def source (S : Set α) (x : I) : J × (α → Bool) :=
  (P.F x,fun a => if a ∈ S then P.left a x else false)

def target (S : Set α) (x : I) : J × (α → Bool) :=
  (P.G x,fun a => if a ∈ S then P.right a x else false)

def reindex (e : L ≃ I) : BinaryPool α L J where
  F := P.F ∘ e
  G := P.G ∘ e
  left a := P.left a ∘ e
  right a := P.right a ∘ e

@[simp] theorem source_reindex (e : L ≃ I) (S : Set α) (x : L) :
    (P.reindex e).source S x = P.source S (e x) := rfl

@[simp] theorem target_reindex (e : L ≃ I) (S : Set α) (x : L) :
    (P.reindex e).target S x = P.target S (e x) := rfl

end BinaryPool

namespace PhaseCycle

variable {F G : I → J} (c : PhaseCycle F G p)

def reindex (e : L ≃ I) : PhaseCycle (F ∘ e) (G ∘ e) p where
  move := (e.trans c.move).trans e.symm
  link i := by simp [c.link (e i)]
  height := c.height
  step i := by
    obtain ⟨hi,hg,hh⟩ := c.step (e i)
    refine ⟨hi,hg,e.injective ?_⟩
    let σ := (e.trans c.move).trans e.symm
    have he (t : ℕ) : e ((σ^t) i) = (c.move^t) (e i) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [pow_succ',pow_succ' c.move,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
        change e (e.symm (c.move (e _))) = _
        rw [Equiv.apply_symm_apply,ih]
    exact (he p).trans hh

end PhaseCycle


end QGCT.Cycles
