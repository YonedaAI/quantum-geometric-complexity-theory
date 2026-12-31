module

public import QGCT.Masking.QuerySparseTest
public import QGCT.Masking.QueryClassicalCompare

/-!
# Frames extracted from an arbitrary effect on phase states

The span of a designated subfamily controls the energy budget. A
positive contraction loses at most one quarter on unit vectors when
its acceptance is replaced by the squared norm of its image.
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

theorem effect_bound {A : Module.End ℂ H} (ha : A.IsSymmetric) (hb : IsEffect A) (x : H) :
    ‖A x‖^2 ≤ prob A x := by
  have hc := ClassicalPath.center_contract ha hb x
  change ‖A x - (x - A x)‖ ≤ ‖x‖ at hc
  have hh : ‖A x - (x-A x)‖^2 ≤ ‖A x + (x-A x)‖^2 := by
    rw [add_sub_cancel]
    exact pow_le_pow_left₀ (norm_nonneg _) hc _
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ)] at hh
  have he : 0 ≤ (inner ℂ (A x) (x-A x)).re := by
    change 0 ≤ RCLike.re (inner ℂ (A x) (x-A x))
    linarith only [hh]
  rw [inner_sub_right,Complex.sub_re,← inner_conj_symm (A x) x,Complex.conj_re] at he
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (A x)).symm.trans_le (sub_nonneg.mp he)

theorem loss (A : Module.End ℂ H) {x : H} (hx : ‖x‖ = 1) :
    prob A x - 1/4 ≤ ‖A x‖^2 := by
  have hc : prob A x ≤ ‖A x‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [hx,one_mul]))
  linarith only [hc,sq_nonneg (‖A x‖ - 1/2)]

def axis (n : ℕ) (i : I) : Space n (Bool × I) :=
  pack fun j => if j = i then rest n else 0

theorem axis_inner (z : Space n (Bool × I)) (i : I) :
    inner ℂ z (axis n i) = inner ℂ (fiber z i) (rest n) := by
  change inner ℂ (pack (fiber z)) _ = _
  rw [axis,pack_inner]
  simp [apply_ite (inner ℂ _)]

theorem axis_frame (n : ℕ) : Frame (axis n (I := I)) := by
  intro z
  simp only [axis_inner]
  refine (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans (by rw [rest_norm,mul_one])) 2).trans_eq ?_
  exact (pack_norm (fiber z)).symm

theorem expansion (S : I → Finset (BitString n)) (f : BooleanFunction n) :
    (∑ i, (normal I:ℂ) • character f (S i) • axis n i) = state S f := by
  ext ⟨⟨y,b,j⟩,a⟩
  simp [axis,state,pack,Finset.sum_apply]
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

variable [Nonempty I] {A : Module.End ℂ (Space n (Bool × I))}

def source (S : I → Finset (BitString n)) (ht : ∀ i, #(S i) ≤ t)
    (ha : A.IsSymmetric) (hb : IsEffect A) : ListFrame n t I (Space n (Bool × I)) where
  S := S
  length := ht
  p _ := normal I
  unit := by rw [sum_const,card_univ,nsmul_eq_mul,normal_sq]
  x i := A (axis n i)
  frame z := by
    have h (i) : inner ℂ z (A (axis n i)) = inner ℂ (A z) (axis n i) := (ha z _).symm
    simp only [h]
    exact (axis_frame n (A z)).trans ((effect_bound ha hb z).trans (hb z).2)

theorem source_value (S : I → Finset (BitString n)) (ht : ∀ i, #(S i) ≤ t)
    (ha : A.IsSymmetric) (hb : IsEffect A) (f : BooleanFunction n) :
    (source S ht ha hb).value f = A (state S f) := by
  rw [← expansion]
  simp only [source,value,entry,map_sum,map_smul]

end Coherent.Sparsify.ListFrame

end QGCT.Masking
