module

public import QGCT.Quantum.SatCorrelationDrift

/-!
# Two records differing only by aggregate parity checks
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {r : ℕ}
abbrev Layout (n k r : ℕ) := ((Fin k × Fin 6) ⊕ Fin r) ≃ Fin n
abbrev Record (k r : ℕ) := (Fin k → Bool × Bool × Bool) × Bool × Bool × BitString r

lemma has_layout (n : ℕ) : Nonempty (Layout n (n/6) (n%6)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin]
  omega

namespace Layout

variable (π : Layout n k r)

def bit (x : BitString n) (j : Fin k) (u : Fin 6) := x (π (.inl (j,u)))

def tailBits (x : BitString n) := fun l : Fin r => x (π (.inr l))

def localBits (x : BitString n) (j : Fin k) :=
  let b := π.bit x j
  (b 0 + b 1,b 4 + b 5,b 1 + b 2 + b 3 + b 4)

def left (mode : Bool) (x : BitString n) (j : Fin k) :=
  π.bit x j 1 + π.bit x j (if mode then 4 else 2)

def right (mode : Bool) (x : BitString n) (j : Fin k) :=
  π.bit x j 3 + π.bit x j (if mode then 2 else 4)

def gap (x : BitString n) := ∑ j, (π.bit x j 2 + π.bit x j 4)

/-- Shared local bits are the same in both worlds. Only the two
aggregate parity checks differ. -/
def view (mode : Bool) (x : BitString n) : Record k r :=
  (π.localBits x,∑ j, π.left mode x j,∑ j, π.right mode x j,π.tailBits x)

lemma local_add (x y : BitString n) : π.localBits (x+y) = π.localBits x + π.localBits y := by
  funext j
  simp only [localBits,bit,Pi.add_apply,Prod.mk_add_mk,Prod.mk.injEq]
  constructor
  · ac_rfl
  constructor <;> ac_rfl

lemma view_add (mode : Bool) (x y : BitString n) :
    π.view mode (x+y) = π.view mode x + π.view mode y := by
  have h₁ (j) : π.left mode (x+y) j = π.left mode x j + π.left mode y j := by
    simp only [left,bit,Pi.add_apply]
    ac_rfl
  have h₂ (j) : π.right mode (x+y) j = π.right mode x j + π.right mode y j := by
    simp only [right,bit,Pi.add_apply]
    ac_rfl
  simp only [view,local_add,h₁,h₂,sum_add_distrib]
  rfl

lemma gap_add (x y : BitString n) : π.gap (x+y) = π.gap x + π.gap y := by
  rw [gap,gap,gap,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [bit,Pi.add_apply];ac_rfl

lemma twice (b : Bool) : b+b=0 := by cases b <;> rfl

def delta (b : Bool) : Record k r := (0,b,b,0)

lemma toggle_mode (x : BitString n) : π.view false x = π.view true x + delta (π.gap x) := by
  simp only [view,delta,Prod.mk_add_mk,Prod.mk.injEq,add_zero,gap,← sum_add_distrib]
  refine ⟨trivial,sum_congr rfl fun j _ => ?_,sum_congr rfl fun j _ => ?_,trivial⟩
  · simp only [left,ite_false,ite_true,Bool.false_eq_true]
    rw [show ∀ a b c : Bool, a+b = a+c+(b+c) from by decide]
  simp only [right,ite_false,ite_true,Bool.false_eq_true]
  rw [show ∀ a b c : Bool, a+c = a+b+(b+c) from by decide]

end Layout

end QGCT.Quantum.SatCorrelation
