module

public import QGCT.Gap.TwistExistence

/-!
# Changing the red and green orientation independently at each stage

The incidence graph is unchanged. The allowed colors on a
stage follow its orientation. The last edge at a connector
uses the orientation of the preceding stage.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

variable {o : Mode k} {u : Edge k → Color → ℕ}

def flag (o : Mode k) : Fin (k+1) → Bool := Fin.cons false o

@[simp] theorem flag_zero (o : Mode k) : flag o 0 = false := rfl

@[simp] theorem flag_succ (o : Mode k) (i : Fin k) : flag o i.succ = o i :=
  Fin.cons_succ _ _ _

def swap (a : Bool) : Equiv.Perm Color := if a then Equiv.swap 0 1 else Equiv.refl _

@[simp] theorem swap_swap (a : Bool) (c : Color) : swap a (swap a c) = c :=
  by cases a <;> simp [swap]

@[simp] theorem swap_red (a : Bool) : swap a 0 = if a then 1 else 0 :=
  by cases a <;> simp [swap]

@[simp] theorem swap_green (a : Bool) : swap a 1 = if a then 0 else 1 :=
  by cases a <;> simp [swap]

@[simp] theorem swap_blue (a : Bool) : swap a 2 = 2 := by
  cases a <;> decide

def sign (o : Mode k) (e : Edge k) :=
  if e.2 = 7 then flag o e.1.castSucc else o e.1

def warp (o : Mode k) (u : Edge k → Color → ℕ) (e : Edge k) (c : Color) :=
  u e (swap (sign o e) c)

@[simp] theorem warp_warp (o : Mode k) (u : Edge k → Color → ℕ) :
    warp o (warp o u) = u := by funext e c; simp [warp]

@[simp] theorem row_warp (o : Mode k) (u : Edge k → Color → ℕ) (e : Edge k) :
    Graph.row (warp o u) e = Graph.row u e := Equiv.sum_comp (swap (sign o e)) (u e)

def variant (o : Mode k) : Graph (Size k) (Vertex k) (Edge k) :=
  { graph k with allowed := fun e c => list e (swap (sign o e) c) }

theorem supported (o : Mode k) (u : Edge k → Color → ℕ) :
    (variant o).Supported (warp o u) ↔ (graph k).Supported u := by
  constructor
  · intro h e c hc
    have hz := h e (swap (sign o e) c)
    simpa only [warp,swap_swap] using hz (by simpa only [variant,graph,swap_swap] using hc)
  exact fun h e c hc => h _ _ hc

structure Fits (o : Mode k) (b : ℕ) (u : Edge k → Color → ℕ) : Prop where
  support : (graph k).Supported u
  bound : ∀ e, Graph.row u e ≤ b
  capacity : ∀ v c, (graph k).port (warp o u) v c ≤ b

theorem from_weight {w : Triple (Size k) → ℕ} (h : Capacity (variant o).family b w) :
    Fits o b (warp o ((variant o).read w)) := by
  obtain ⟨he,hv⟩ := ((variant o).bound_iff _).mp h
  refine ⟨(supported o _).mp ?_,?_,?_⟩
  · rw [warp_warp]
    exact (variant o).read_support w
  · simpa only [row_warp] using he
  rw [warp_warp]
  exact hv

end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
