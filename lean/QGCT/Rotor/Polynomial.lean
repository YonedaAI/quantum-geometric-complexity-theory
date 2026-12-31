module

public import QGCT.Rotor.Frame
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rectangular matrix polynomials in two dichotomic observables

Each row is a finite sum of words with a source column and a complex
coefficient. A bound is an inequality for squared norms of all input
vectors. It includes the zero and rectangular cases.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Experiment (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  op : Bool → V →ₗᵢ[ℂ] V
  twice : ∀ b v, op b (op b v) = v

variable {I O : Type*}

structure Term (I : Type*) where
  source : I
  scalar : ℂ
  letters : List Bool

abbrev Test (I O : Type*) := O → List (Term I)

variable (A : Experiment E)

theorem Experiment.symm (b : Bool) (v w : E) :
    ⟪A.op b v,w⟫_ℂ = ⟪v,A.op b w⟫_ℂ := by
  have h := (A.op b).inner_map_map v (A.op b w)
  rwa [A.twice] at h

def run (v : E) : List Bool → E
  | [] => v
  | b::w => A.op b (run v w)

def row (v : I → E) : List (Term I) → E
  | [] => 0
  | t::l => t.scalar • run A (v t.source) t.letters + row v l

def act (p : Test I O) (v : I → E) : O → E := fun j => row A v (p j)

def energy [Fintype I] (v : I → E) := ∑ i, ‖v i‖^2

def Bounds [Fintype I] [Fintype O] (p : Test I O) (C : ℝ) :=
  ∀ v : I → E, energy (act A p v) ≤ C * energy v

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Factor (A : Experiment E) (B : Experiment F) where
  map : E →ₗ[ℂ] F
  intertwine : ∀ b v, map (A.op b v) = B.op b (map v)

namespace Factor
variable {A} {B : Experiment F} (q : Factor A B)

theorem words (v : E) (w : List Bool) :
    q.map (run A v w) = run B (q.map v) w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [run,run,q.intertwine,ih]

theorem linear (v : I → E) (l : List (Term I)) :
    q.map (row A v l) = row B (q.map ∘ v) l := by
  induction l with
  | nil => exact map_zero _
  | cons t l ih => rw [row,row,map_add,map_smul,q.words,ih]; rfl

theorem actions (v : I → E) (p : Test I O) :
    q.map ∘ act A p v = act B p (q.map ∘ v) :=
  funext fun j => q.linear v (p j)

end Factor
end QGCT.Rotor
