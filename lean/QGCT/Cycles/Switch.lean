module

public import QGCT.Cycles.OneBit

/-!
# Temporal reachability through binary marks
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

/-- A stage labels parallel tracks. A visible set determines the classes
inside which that stage permits arbitrary routing. -/
structure Stage (α X : Type*) where
  key : X → X
  bit : α → X → Bool

abbrev Network (α X : Type*) := List (Stage α X)

def Stage.tag (g : Stage α X) (S : Set α) (x : X) : X × (α → Bool) :=
  (g.key x, fun a => if a∈S then g.bit a x else false)

def Stage.identity : Stage α X := ⟨id,fun _ _ => false⟩

theorem Stage.identity_injective (S : Set α) :
    Function.Injective (Stage.tag (Stage.identity : Stage α X) S) :=
  fun _ _ h => congrArg Prod.fst h

def Stage.spread (g : Stage α X) (S : Set α) (R : Set X) : Set X :=
  {y | ∃ x ∈ R, g.tag S x=g.tag S y}

theorem Stage.stationary (g : Stage α X) (S : Set α) (R : Set X) : R ⊆ g.spread S R :=
  fun x hx => ⟨x,hx,rfl⟩

theorem Stage.closed {g : Stage α X} (R : Set X) {x y : X} (he : g.tag S x=g.tag S y) :
    x ∈ g.spread S R ↔ y ∈ g.spread S R :=
  ⟨fun ⟨z,hz,h⟩ => ⟨z,hz,h.trans he⟩,fun ⟨z,hz,h⟩ => ⟨z,hz,h.trans he.symm⟩⟩

def reach (S : Set α) (D : Network α X) (R : Set X) : Set X :=
  D.foldl (fun A g => g.spread S A) R

@[simp] theorem reach_nil (S : Set α) (R : Set X) : reach S [] R = R := rfl

@[simp] theorem reach_cons (S : Set α) (g : Stage α X) (D : Network α X) (R : Set X) :
    reach S (g::D) R = reach S D (g.spread S R) := rfl

theorem reach_append (S : Set α) (D E : Network α X) (R : Set X) :
    reach S (D++E) R = reach S E (reach S D R) := by simp [reach]

def layer (D : Network α X) (k : ℕ) := (Stage.identity::D).getD k Stage.identity

def reached (S : Set α) (D : Network α X) (s : X) (k : ℕ) := reach S (D.take k) {s}

@[simp] theorem reached_zero (S : Set α) (D : Network α X) (s : X) :
    reached S D s 0={s} := rfl

@[simp] theorem reached_last (S : Set α) (D : Network α X) (s : X) :
    reached S D s D.length=reach S D {s} := by rw [reached,List.take_length]

theorem reached_next (S : Set α) (D : Network α X) (s : X) (hk : k<D.length) :
    reached S D s (k+1) = (layer D (k+1)).spread S (reached S D s k) := by
  rw [reached,List.take_succ_eq_append_getElem hk,reach_append]
  simp [layer,List.getD_eq_getElem?_getD,hk,reached]

theorem reached_closed {D : Network α X} (s : X) (hk : k≤D.length)
    {x y : X} (he : (layer D k).tag S x = (layer D k).tag S y) :
    x ∈ reached S D s k ↔ y ∈ reached S D s k := by
  cases k with
  | zero => rw [Stage.identity_injective S he]
  | succ k =>
    rw [reached_next S D s (by omega : k<D.length)]
    exact Stage.closed _ he


end Switching

end QGCT.Cycles
