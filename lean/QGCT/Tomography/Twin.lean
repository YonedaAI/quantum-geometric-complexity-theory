module

public import QGCT.Tomography.Coupling

/-!
# Two-branch propagation of finite Gram identities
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
variable {I : Type*} (A : Experiment E) (x : I → E) (B : Experiment F) (y : I → F)
    (L : ℕ) (b : Bool)

def twin := graph (state A x L) (state B y L)
def sides := graph (pairVec A (state A x L) b) (pairVec B (state B y L) b)

def action (A : Experiment E) (B : Experiment F) (b : Bool) (p : E × F) :=
  (A.op b p.1, B.op b p.2)

theorem first_le : twin A x B y L ≤ sides A x B y L b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  exact graph_mem (pairVec A (state A x L) b) (pairVec B (state B y L) b) (false,p)

theorem last_le : sides A x B y L b ≤ twin A x B y (L+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨c,p⟩,rfl⟩
  cases c
  · exact graph_mem (state A x (L+1)) (state B y (L+1)) (extend p)
  exact graph_mem (state A x (L+1)) (state B y (L+1)) (push b p)

theorem stable (p : E × F) (hp : p ∈ sides A x B y L b) :
    action A B b p ∈ sides A x B y L b := by
  unfold sides graph at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨⟨c,j⟩,rfl⟩ := hp
    refine Submodule.subset_span ⟨(!c,j),?_⟩
    cases c <;> simp [action,pairVec,A.twice,B.twice]
  | zero =>
    rw [show action A B b 0 = 0 by simp [action]]
    exact Submodule.zero_mem _
  | add p q _ _ ih ik =>
    rw [show action A B b (p+q) = action A B b p + action A B b q by simp [action]]
    exact Submodule.add_mem _ ih ik
  | smul r p _ ih =>
    rw [show action A B b (r • p) = r • action A B b p by simp [action]]
    exact Submodule.smul_mem _ r ih

variable {A x B y L}

theorem determines (hg : gram ℂ (state A x L) = gram ℂ (state B y L))
    {K : ℕ} (hh : ∀ b, twin A x B y L = sides A x B y K b) :
    table A x = table B y := by
  have h (i : I) (w : List Bool) : (run A (x i) w,run B (y i) w) ∈ twin A x B y L := by
    induction w with
    | nil => exact graph_mem (state A x L) (state B y L) (i,⟨[],Nat.zero_le _⟩)
    | cons b w ih =>
      rw [hh b] at ih ⊢
      exact stable _ _ _ _ _ _ _ ih
  funext i j w
  exact matched hg (h i []) (h j w)

end QGCT.Tomography
