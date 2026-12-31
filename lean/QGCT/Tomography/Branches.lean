module

public import QGCT.Tomography.Odd
public import QGCT.Rotor.Sharp

/-!
# The next layer in an orbit of two involutions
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

variable {I : Type*} (A : Experiment E) (x : I → E) (L : ℕ) (b : Bool)

def branch := Submodule.span ℂ (Set.range (pairVec A (state A x L) b))

def extra := Submodule.span ℂ (Set.range (fun i => ray A (x i) b (L+1)))

instance [Fintype I] : FiniteDimensional ℂ (branch A x L b) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

instance [Fintype I] : FiniteDimensional ℂ (extra A x L b) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem state_span : Submodule.span ℂ (Set.range (state A x L)) = ball A x L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,w,hw⟩,rfl⟩
    exact reached A x i w hw
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,k⟩,rfl⟩
  apply Submodule.subset_span
  let n := (k.val+1)/2
  let c := decide (k.val%2 = 0)
  have hn : (path c n).length ≤ L := by rw [path_length]; unfold n; omega
  exact ⟨(i,⟨_,hn⟩),path_eq A c (x i) n⟩

theorem base_le_branch : ball A x L ≤ branch A x L b := by
  rw [← state_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  exact Submodule.subset_span ⟨(false,p),rfl⟩

theorem extra_le : extra A x L b ≤ branch A x L b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  exact ⟨(true,i,⟨path (!b) L,(path_length _ _).le⟩),
    congrArg (A.op b) (path_eq A (!b) (x i) L)⟩

theorem branch_le : branch A x L b ≤ ball A x (L+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨c,i,w,hw⟩,rfl⟩
  cases c
  · exact reached A x i w (by omega)
  exact reached A x i (b::w) (by simp [hw])

theorem one_step (i : I) {w : List Bool} (h : w.length ≤ L) :
    A.op b (run A (x i) w) ∈ ball A x L ⊔ extra A x L b := by
  obtain ⟨n,c,hn,he⟩ := alternate A (x i) w
  rw [he]
  by_cases hl : n < L
  · apply Submodule.mem_sup_left
    rw [← path_eq]
    exact reached A x i (b :: path c n) (by rw [List.length_cons,path_length]; omega)
  have heq : n = L := by omega
  subst n
  cases L with
  | zero =>
    apply Submodule.mem_sup_right
    exact Submodule.subset_span ⟨i,rfl⟩
  | succ r =>
    by_cases hcb : c = b
    · subst c
      rw [ray,A.twice]
      exact Submodule.mem_sup_left (ray_mem A x _ (by omega) _ _)
    have hf : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,rfl⟩)

end QGCT.Tomography
