module

public import QGCT.Gap.DenSeparation

/-!
# Homogeneous addition systems as exactness constraints

At scale N a distinguished variable takes the value N.
Every variable is a nonnegative integer at most N, and
every equation expresses the sum of two variables as
another variable.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

structure System (V E : Type) where
  unit : V
  x : E → V
  y : E → V
  z : E → V

namespace System

structure Represents (A : System V E) (N : ℕ) (t : V → ℕ) : Prop where
  bounded : ∀ v, t v ≤ N
  start : t A.unit = N
  add : ∀ e, t (A.x e) + t (A.y e) = t (A.z e)

def Accepts (A : System V E) (N : ℕ) := ∃ t, A.Represents N t

def Positive (A : System V E) := ∃ N, 0 < N ∧ A.Accepts N

variable {A : System V E}

theorem zero (A : System V E) : A.Accepts 0 :=
  ⟨fun _ => 0,fun _ => le_rfl,rfl,fun _ => rfl⟩

theorem Accepts.add (h : A.Accepts N) (g : A.Accepts M) : A.Accepts (N+M) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := g
  refine ⟨fun v => s v+t v,fun v => Nat.add_le_add (hs.bounded v) (ht.bounded v),?_,?_⟩
  · rw [hs.start,ht.start]
  intro e
  rw [add_add_add_comm,hs.add,ht.add]

end System

end QGCT.Gap.Cover.Spectrum
