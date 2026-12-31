module

public import QGCT.Tomography.Align

/-!
# Interpolating prescribed transitions by a single reflection

The plus and minus vectors are orthogonal. Reflecting in the span
of the plus vectors exchanges all pairs simultaneously.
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

variable {J : Type*} {x y : J → E}

structure Paired (x y : J → E) : Prop where
  direct : ∀ i j, ⟪x i,x j⟫_ℂ = ⟪y i,y j⟫_ℂ
  mixed : ∀ i j, ⟪x i,y j⟫_ℂ = ⟪y i,x j⟫_ℂ

def plus (x y : J → E) := Submodule.span ℂ (Set.range (fun i => x i + y i))

theorem negative (h : Paired x y) (j : J) : x j - y j ∈ (plus x y)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  unfold plus at hv
  induction hv using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    change ⟪x i + y i,x j - y j⟫_ℂ = 0
    rw [inner_add_left,inner_sub_right,inner_sub_right,h.direct,h.mixed]
    ring
  | zero => exact inner_zero_left _
  | add _ _ _ _ h₁ h₂ => rw [inner_add_left,h₁,h₂,add_zero]
  | smul r _ _ hh => rw [inner_smul_left,hh,mul_zero]

theorem exchange [(plus x y).HasOrthogonalProjection] (h : Paired x y) (j : J) :
    (plus x y).reflection (x j) = y j := by
  let R := (plus x y).reflection
  have hp : x j + y j ∈ plus x y := Submodule.subset_span ⟨j,rfl⟩
  have hh := Submodule.reflection_mem_subspace_eq_self hp
  have ht := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg (negative h j)
  rw [map_add] at hh
  rw [map_sub] at ht
  change R (x j) = y j
  apply smul_right_injective E (by norm_num : (2:ℂ) ≠ 0)
  change (2:ℂ) • R (x j) = (2:ℂ) • y j
  rw [two_smul,two_smul,show R (x j) + R (x j) =
    (R (x j) + R (y j)) + (R (x j) - R (y j)) by abel]
  change ((plus x y).reflection (x j) + (plus x y).reflection (y j)) +
    ((plus x y).reflection (x j) - (plus x y).reflection (y j)) = _
  rw [hh,ht]
  abel

def realize [FiniteDimensional ℂ E] (a b : Bool → J → E) : Experiment E where
  op c := (plus (a c) (b c)).reflection.toLinearIsometry
  twice _ _ := Submodule.reflection_reflection _ _

theorem realize_eq [FiniteDimensional ℂ E] {a b : Bool → J → E}
    (h : ∀ c, Paired (a c) (b c)) (c : Bool) (j : J) :
    (realize a b).op c (a c j) = b c j := exchange (h c) j

end QGCT.Tomography
