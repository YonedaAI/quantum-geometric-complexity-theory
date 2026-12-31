module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Generalized program states and finite-dimensional compressions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open InnerProductSpace ContinuousLinearMap Filter Finset
open scoped Classical ComplexConjugate InnerProductSpace

namespace QGCT.Quantum.Reuse

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Op (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
abbrev Form (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := Op H → ℂ

/-- An expectation functional. The last condition bounds the real part
by any common upper bound on its numerical range. It includes
vector states, their mixtures, and limits in the product topology. -/
def State (ω : Form H) : Prop :=
  (∀ A B, ω (A+B) = ω A + ω B) ∧
  (∀ (z : ℂ) A, ω (z • A) = z * ω A) ∧
  (∀ A, ‖ω A‖ ≤ ‖A‖) ∧
  ∀ (A : Op H) (c : ℝ), (∀ v, (inner ℂ v (A v)).re ≤ c * ‖v‖^2) → (ω A).re ≤ c

def vector (v : H) : Form H := fun A => inner ℂ v (A v)

variable {ω : Form H} {v : H}

lemma vector_state (hv : ‖v‖ = 1) : State (vector v) := by
  refine ⟨fun A B => ?_,fun z A => ?_,fun A => ?_,fun A c h => ?_⟩
  · simp [vector,inner_add_right]
  · simp [vector,inner_smul_right]
  · refine (norm_inner_le_norm v (A v)).trans ?_
    rw [hv,one_mul]
    simpa only [hv,mul_one] using A.le_opNorm v
  simpa [vector,hv] using h v

def State.linear (h : State ω) : Op H →L[ℂ] ℂ :=
  ({ toFun := ω
     map_add' := h.1
     map_smul' := fun z A => h.2.1 z A } : Op H →ₗ[ℂ] ℂ).mkContinuous 1
    (fun A => by simpa using h.2.2.1 A)

@[simp] lemma State.linear_apply (h : State ω) (A : Op H) : h.linear A = ω A := rfl

lemma State.sub (h : State ω) (A B : Op H) : ω (A-B) = ω A - ω B :=
  map_sub h.linear A B

lemma State.re_eq (h : State ω) {A B : Op H}
    (he : ∀ v, (inner ℂ v (A v)).re = (inner ℂ v (B v)).re) :
    (ω A).re = (ω B).re := by
  have hh (U V : Op H) (hv : ∀ v, (inner ℂ v (U v)).re = (inner ℂ v (V v)).re) :
      (ω U).re ≤ (ω V).re := by
    have hs := h.2.2.2 (U-V) 0 (by
      intro v
      simp [inner_sub_right,hv v])
    rwa [h.sub,Complex.sub_re,sub_nonpos] at hs
  exact le_antisymm (hh A B he) (hh B A (fun v => (he v).symm))

lemma closed_all {X : Type*} [TopologicalSpace X] {I : Sort*}
    {p : X → I → Prop} (h : ∀ i, IsClosed {x | p x i}) :
    IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma closed_states : IsClosed {ω : Form H | State ω} := by
  have hc (A : Op H) : Continuous (fun ω : Form H => ω A) := continuous_apply _
  unfold State
  simp only [Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact closed_all fun A => closed_all fun B =>
      isClosed_eq (hc (A+B)) ((hc A).add (hc B))
  · exact closed_all fun z => closed_all fun A =>
      isClosed_eq (hc (z • A)) (continuous_const.mul (hc A))
  · exact closed_all fun A => isClosed_le (hc A).norm continuous_const
  refine closed_all fun A => closed_all fun c => closed_all fun _ => ?_
  exact isClosed_le (Complex.continuous_re.comp (hc A)) continuous_const

lemma compact_states : IsCompact {ω : Form H | State ω} := by
  have hh := isCompact_univ_pi (fun A : Op H => isCompact_closedBall (0:ℂ) ‖A‖)
  refine hh.of_isClosed_subset closed_states ?_
  intro ω hω A _
  simpa [Metric.mem_closedBall] using hω.2.2.1 A

variable (V : Submodule ℂ H) [FiniteDimensional ℂ V]

lemma vector_project (v : H) :
    (vector v V.starProjection).re = ‖V.starProjection v‖^2 := by
  unfold vector
  rw [← V.inner_starProjection_left_eq_right]
  exact V.re_inner_starProjection_eq_normSq v

lemma State.project_nonneg (h : State ω) : 0 ≤ (ω V.starProjection).re := by
  have hh := h.2.2.2 (-V.starProjection) 0 (by
    intro v
    change (vector v (-V.starProjection)).re ≤ _
    simpa [vector,inner_neg_right] using
      (show 0 ≤ (vector v V.starProjection).re by rw [vector_project];positivity))
  have ht : ω (-V.starProjection) = -ω V.starProjection := map_neg h.linear _
  simpa [ht] using hh

lemma State.project_le (h : State ω) : (ω V.starProjection).re ≤ 1 :=
  (Complex.re_le_norm _).trans ((h.2.2.1 _).trans V.starProjection_norm_le)

lemma State.tail (h : State ω) {T : Op H} (ht : ∀ v, ‖T v‖ ≤ ‖v‖) :
    (ω (Vᗮ.starProjection * T * Vᗮ.starProjection)).re ≤ 1 - (ω V.starProjection).re := by
  have hh := h.2.2.2 (Vᗮ.starProjection * T * Vᗮ.starProjection + V.starProjection) 1 (by
    intro v
    change (inner ℂ v (Vᗮ.starProjection (T (Vᗮ.starProjection v)) +
      V.starProjection v)).re ≤ _
    rw [inner_add_right,Complex.add_re,← Vᗮ.inner_starProjection_left_eq_right,one_mul]
    have hp : (inner ℂ v (V.starProjection v)).re = ‖V.starProjection v‖^2 := vector_project V v
    have hb := (Complex.re_le_norm (inner ℂ (Vᗮ.starProjection v) (T (Vᗮ.starProjection v)))).trans
      (norm_inner_le_norm _ _)
    linarith only [hp,hb,Submodule.norm_sq_eq_add_norm_sq_starProjection v V,
      mul_le_mul_of_nonneg_left (ht (Vᗮ.starProjection v)) (norm_nonneg (Vᗮ.starProjection v))])
  rw [h.1,Complex.add_re] at hh
  linarith only [hh]

lemma State.abs_tail (h : State ω) {T : Op H} (ht : ∀ v, ‖T v‖ ≤ ‖v‖) :
    |(ω (Vᗮ.starProjection * T * Vᗮ.starProjection)).re| ≤ 1 - (ω V.starProjection).re := by
  apply abs_le.mpr
  refine ⟨?_,h.tail V ht⟩
  have hh := h.tail V (T:=-T) (fun v => by simpa using ht v)
  rw [mul_neg,neg_mul,show ∀ A, ω (-A) = -ω A from fun A => map_neg h.linear A,
    Complex.neg_re] at hh
  linarith only [hh]

lemma State.decompose (h : State ω) {T : Op H} (ht : T.toLinearMap.IsSymmetric) :
    (ω T).re = (ω (T * V.starProjection)).re +
      (ω (Vᗮ.starProjection * T * V.starProjection)).re +
      (ω (Vᗮ.starProjection * T * Vᗮ.starProjection)).re := by
  have hsum : V.starProjection + Vᗮ.starProjection = 1 := by
    ext v
    exact V.starProjection_add_starProjection_orthogonal v
  have he : T = T * V.starProjection + V.starProjection * T * Vᗮ.starProjection +
      Vᗮ.starProjection * T * Vᗮ.starProjection := by
    rw [add_assoc,← add_mul,← add_mul,hsum]
    change T = T * V.starProjection + 1 * T * Vᗮ.starProjection
    rw [one_mul,← mul_add,hsum]
    exact (mul_one T).symm
  have hb : (ω (V.starProjection * T * Vᗮ.starProjection)).re =
      (ω (Vᗮ.starProjection * T * V.starProjection)).re := by
    apply h.re_eq
    intro v
    change (inner ℂ v (V.starProjection (T (Vᗮ.starProjection v)))).re =
      (inner ℂ v (Vᗮ.starProjection (T (V.starProjection v)))).re
    rw [← V.inner_starProjection_left_eq_right,← Vᗮ.inner_starProjection_left_eq_right]
    have hv : inner ℂ (V.starProjection v) (T (Vᗮ.starProjection v)) =
        inner ℂ (T (V.starProjection v)) (Vᗮ.starProjection v) := (ht _ _).symm
    rw [hv]
    exact inner_re_symm (𝕜:=ℂ) (T (V.starProjection v)) (Vᗮ.starProjection v)
  conv_lhs => rw [he,h.1,h.1,Complex.add_re,Complex.add_re,hb]

end QGCT.Quantum.Reuse
