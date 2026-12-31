module

public import QGCT.Masking.QuerySparsePacking

/-!
# Realizing a contractive frame with a binary effect

A dummy branch supplies any missing mass. The analysis map is a
contraction by the frame inequality, so its Gram operator is legal.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Sparsify.ListFrame

open Fingerprint
open Coherent.Dense.Quadratic (Sparse)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I J : Type} [Fintype I] [Fintype J] {n t q s : ℕ} {R : ℝ}

def analyze (D : ListFrame n t I H) : Space n (Bool × I) →ₗ[ℂ] H where
  toFun z := ∑ i, (inner ℂ (rest n) (fiber z i)) • D.x i
  map_add' z w := by
    have h (i : I) : fiber (z+w) i = fiber z i + fiber w i := rfl
    simp only [h,inner_add_right,add_smul,sum_add_distrib]
  map_smul' c z := by
    have h (i : I) : fiber (c • z) i = c • fiber z i := rfl
    simp only [h,inner_smul_right,smul_sum,smul_smul,RingHom.id_apply]

theorem analyze_le (D : ListFrame n t I H) (z : Space n (Bool × I)) :
    ‖D.analyze z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  let w := D.analyze z
  have h (i : I) :
      2 * (inner ℂ (rest n) (fiber z i) * inner ℂ w (D.x i)).re ≤
        ‖fiber z i‖ ^ 2 + ‖inner ℂ w (D.x i)‖ ^ 2 := by
    have hi := Complex.re_le_norm (inner ℂ (rest n) (fiber z i) * inner ℂ w (D.x i))
    rw [norm_mul] at hi
    have ht := norm_inner_le_norm (𝕜 := ℂ) (rest n) (fiber z i)
    rw [rest_norm,one_mul] at ht
    linarith only [hi,mul_le_mul_of_nonneg_right ht (norm_nonneg (inner ℂ w (D.x i))),
      sq_nonneg (‖fiber z i‖ - ‖inner ℂ w (D.x i)‖)]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← mul_sum,← pack_norm,pack_fiber] at hh
  have he : ‖w‖ ^ 2 =
      ∑ i, (inner ℂ (rest n) (fiber z i) * inner ℂ w (D.x i)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (inner ℂ w (∑ i, (inner ℂ (rest n) (fiber z i)) • D.x i)).re = _
    simp only [inner_sum,inner_smul_right,Complex.re_sum]
  change ‖w‖ ^ 2 ≤ _
  linarith only [he,hh,D.frame w]

theorem analyze_finish (D : ListFrame n t I H) (f : BooleanFunction n) :
    D.analyze (finish D.p D.S f) = D.value f := by
  change (∑ i, (inner ℂ (rest n) (fiber (finish D.p D.S f) i)) • D.x i) = _
  simp only [finish,fiber_pack,inner_smul_right,inner_self_eq_norm_sq_to_K,rest_norm,
    one_pow,RCLike.ofReal_one,mul_one,value,entry,smul_smul]

def complete (D : ListFrame n t I H) : ListFrame n t (Option I) H where
  S i := Option.elim i ∅ D.S
  length := by rintro (_|i); exact Nat.zero_le _;exact D.length i
  p i := Option.elim i (Real.sqrt (1-∑ i, D.p i ^ 2)) D.p
  unit := by
    simp only [Fintype.sum_option,Option.elim,Real.sq_sqrt (sub_nonneg.mpr D.unit)]
    linarith
  x i := Option.elim i 0 D.x
  frame z := by simpa [Fintype.sum_option,Option.elim] using D.frame z

variable [FiniteDimensional ℂ H]

theorem test (D : ListFrame n t I H) (hq : Fintype.card I + 1 ≤ 2^q) :
    ∃ E : Experiment n t, Sparse E (q+2) (fun _ => 0) ∧
      ∀ f, E.accept f = ‖D.value f‖^2 := by
  let T := D.complete.analyze
  have he (z) : prob (LinearMap.adjoint T ∘ₗ T) z = ‖T z‖ ^ 2 := by
    rw [prob,LinearMap.comp_apply,LinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have ha : IsEffect (LinearMap.adjoint T ∘ₗ T) := by
    intro z
    rw [he]
    exact ⟨sq_nonneg _,D.complete.analyze_le z⟩
  have hp : ∑ i, D.complete.p i^2 = 1 := by
    simp only [complete,Fintype.sum_option,Option.elim,Real.sq_sqrt (sub_nonneg.mpr D.unit)]
    ring
  obtain ⟨E,hs,hE⟩ := realizes D.complete.S D.complete.length hp
    (q := q) (by simpa using hq) (LinearMap.isSymmetric_adjoint_comp_self T) ha
  refine ⟨E,hs,fun f => ?_⟩
  rw [hE,he]
  unfold T
  rw [analyze_finish]
  simp [value,entry,complete,Fintype.sum_option,Option.elim]

end Coherent.Sparsify.ListFrame

end QGCT.Masking
