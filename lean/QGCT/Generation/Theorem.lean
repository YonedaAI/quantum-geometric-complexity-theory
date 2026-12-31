module

public import QGCT.Generation.Unitary
public import QGCT.Generation.Threshold

/-!
# Exact spanning cost of one reflection and a regular unitary action
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

open QGCT.Marked

variable {G W : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype W] [DecidableEq W] (S : G → Matrix W W ℂ) (v : W → ℂ)
variable {α : Type*} (D : Travel G α) (b : ℕ)

def controls : Option α → Matrix W W ℂ
  | .none => reflection v
  | .some x => S (D.move x)

def charge (D : Travel G α) (b : ℕ) : Option α → ℕ
  | .none => b
  | .some x => D.cost x

def spans (d : ℕ) := budget (controls S v D) (charge D b) d = ⊤

variable {S v}

theorem Regular.spanning (h : Regular S v) (d : ℕ) :
    spans S v D b d ↔ ∀ i j : G, i ≠ j → D.dist i + b + D.dist j ≤ d := by
  obtain ⟨T,hs,hp,_⟩ := h.realized
  have he : controls S v D = T.act D T.mirror := by
    funext a
    cases a <;> simp [controls,Table.act,Table.mirror,hs,hp,reflection]
  rw [spans,he]
  exact T.threshold D b d

theorem Regular.price (h : Regular S v) (p q : G) (hpq : p ≠ q)
    (hm : ∀ i j : G, i ≠ j → D.dist i + D.dist j ≤ D.dist p + D.dist q) :
    IsLeast {d | spans S v D b d} (D.dist p + b + D.dist q) := by
  constructor
  · apply (h.spanning D b _).mpr
    intro i j hij
    have := hm i j hij
    omega
  intro d hd
  exact (h.spanning D b d).mp hd _ _ hpq

end QGCT.Generation
