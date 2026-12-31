module

public import QGCT.Tomography.Twin

/-!
# When a single finite table determines every later moment
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {I : Type*} {A : Experiment E} {x : I → E} {B : Experiment F} {y : I → F}
    {L : ℕ}

/-- No other choice of the operators on the original space and probes
can change a later moment while preserving the initial window. -/
def Determines (A : Experiment E) (x : I → E) (N : ℕ) :=
  ∀ B : Experiment E, Fits (table A x) N B x → table A x = table B x

def FullStep (A : Experiment E) (x : I → E) (L : ℕ) :=
  ∀ b, branch A x L b = ball A x (L+1)

def Flat (A : Experiment E) (x : I → E) (L : ℕ) := ball A x (L+1) = ball A x L

theorem FullStep.forces (h : FullStep A x L) (he : Fits (table A x) (2*(L+1)) B y) :
    table A x = table B y := by
  have hg := ((fits A x _).base_eq (L := L+1) le_rfl).trans (he.base_eq le_rfl).symm
  refine determines hg (K := L) fun b => le_antisymm ?_ (last_le ..)
  refine restrict_graph hg (last_le A x B y L b) ?_
  rw [state_span]
  exact (h b).ge

theorem Flat.forces (h : Flat A x L) (he : Fits (table A x) (2*L+1) B y) :
    table A x = table B y := by
  have hg := ((fits A x (2*L+1)).base_eq (L := L) (by omega)).trans
    (he.base_eq (by omega)).symm
  refine determines hg (K := L) fun b => le_antisymm (first_le ..) ?_
  have hd := (doubled (fits A x (2*L+1)).paired b).trans (doubled he.paired b).symm
  refine restrict_graph hd (first_le A x B y L b) ?_
  rw [state_span]
  exact (branch_le A x L b).trans h.le

theorem FullStep.determines (h : FullStep A x L) : Determines A x (2*(L+1)) :=
  fun _ he => h.forces he

theorem Flat.determines (h : Flat A x L) : Determines A x (2*L+1) :=
  fun _ he => h.forces he

end QGCT.Tomography
