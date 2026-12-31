module

public import QGCT.TensorPricing.WebPrice
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Euclidean triangles have positive median excess

For arm lengths aᵢ, put L = ∑ 1/aᵢ. The distance from any point to
the three sites sums to at least half the perimeter plus 1/L. This
explicit bound holds in a real inner product space of any dimension.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open Real (log)
open scoped RealInnerProductSpace

namespace QGCT.TensorPricing.Sites
open Rounding Triangle

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] (T : Sites P)

def inverseSum := ∑ i, (T.leg i)⁻¹

omit [InnerProductSpace ℝ P] in
theorem inverseSum_pos : 0 < T.inverseSum :=
  sum_pos (fun i _ => inv_pos.mpr (T.pos i)) univ_nonempty

def drift (z : P) (i : Fin 3) :=
  2*T.profile z i + (T.profile z i)^2 * (T.leg i)⁻¹

def ray (z : P) (i : Fin 3) := (T.leg i)⁻¹ • (T.site i - z)

omit [InnerProductSpace ℝ P] in
theorem norm_decomposition (z : P) (i : Fin 3) :
    ‖T.site i-z‖^2 = (T.leg i)^2 + T.leg i*T.drift z i := by
  unfold drift profile
  rw [dist_comm,dist_eq_norm]
  have ha := (T.pos i).ne'
  field_simp
  ring

theorem square_ray (z : P) (i : Fin 3) :
    ‖T.ray z i‖^2 = 1 + T.drift z i * (T.leg i)⁻¹ := by
  rw [← real_inner_self_eq_norm_sq,ray,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,T.norm_decomposition]
  have ha := (T.pos i).ne'
  field_simp

theorem ray_product (z : P) (i j : Fin 3) (hij : i ≠ j) :
    2 * ⟪T.ray z i,T.ray z j⟫ =
      T.drift z i * (T.leg j)⁻¹ + T.drift z j * (T.leg i)⁻¹ - 2 := by
  have h := norm_sub_sq_real (T.site i - z) (T.site j - z)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm,T.lengths _ _ hij,
    T.norm_decomposition,T.norm_decomposition] at h
  have he : 2*⟪T.site i - z,T.site j - z⟫ =
      T.leg i*T.drift z i + T.leg j*T.drift z j - 2*T.leg i*T.leg j := by
    linarith only [h]
  rw [ray,ray,real_inner_smul_left,real_inner_smul_right]
  have ha := (T.pos i).ne'
  have hb := (T.pos j).ne'
  field_simp
  linarith only [he]

theorem weighted_variance (z : P) :
    ‖T.ray z 0+T.ray z 1+T.ray z 2‖^2 + 3 = T.inverseSum * ∑ i, T.drift z i := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, mul_add 2,
    T.square_ray, T.square_ray, T.square_ray,
    T.ray_product z 0 1 (by decide), T.ray_product z 0 2 (by decide),
    T.ray_product z 1 2 (by decide), inverseSum, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

omit [InnerProductSpace ℝ P] in
theorem squared_offset (z : P) (i : Fin 3) :
    (T.profile z i)^2 ≤ (∑ j, T.profile z j)^2 := by
  obtain ⟨j,k,hij,hik,hjk⟩ := other i
  rw [sum3 _ hij hik hjk]
  apply sq_le_sq'
  · linarith only [T.coordinates z i j hij, T.coordinates z i k hik]
  linarith only [T.coordinates z j k hjk]

theorem euclidean_excess (z : P) : 1 ≤ T.inverseSum * ∑ i, T.profile z i := by
  let s := ∑ i, T.profile z i
  have h₀ : 0 ≤ s := by
    unfold s profile
    rw [sum_sub_distrib, sub_nonneg]
    simpa [half] using T.zero_gap z
  have h₁ : (∑ i, T.drift z i) ≤ 2*s+s^2*T.inverseSum := by
    rw [inverseSum, show s = ∑ i,T.profile z i from rfl, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (T.squared_offset z i) (inv_pos.mpr (T.pos i)).le)
  let a := T.inverseSum*s
  have hb : 3 ≤ 2*a+a^2 := by
    calc
      _ ≤ T.inverseSum * ∑ i, T.drift z i :=
        (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (T.weighted_variance z)
      _ ≤ T.inverseSum * (2*s+s^2*T.inverseSum) :=
        mul_le_mul_of_nonneg_left h₁ T.inverseSum_pos.le
      _ = _ := by unfold a; ring
  have ha := mul_nonneg T.inverseSum_pos.le h₀
  change 1 ≤ a
  change 0 ≤ a at ha
  nlinarith

theorem euclidean_gap : T.Gap (T.inverseSum⁻¹/3) := by
  intro z
  have h := (div_le_iff₀ T.inverseSum_pos).mpr
    (show 1 ≤ (∑ i,T.profile z i)*T.inverseSum by rw [mul_comm]; exact T.euclidean_excess z)
  rw [one_div] at h
  unfold profile at h
  rw [sum_sub_distrib] at h
  unfold half
  linarith only [h]

theorem euclidean_price (K : Type*) [Field K] {r : ℕ} (hr : 0 < r) :
    T.half*log r + T.inverseSum⁻¹/6*(minUnitCost K r - 3/2*log r) ≤ T.price K r := by
  have hu := (inv_pos.mpr T.inverseSum_pos)
  have h := T.price_gap K hr (by positivity) T.euclidean_gap
  linarith

theorem euclidean_strict (K : Type*) [Field K] {r : ℕ} (hr : 2 ≤ r) :
    T.half*log r < T.price K r := by
  have hu := inv_pos.mpr T.inverseSum_pos
  exact T.price_strict K hr (by positivity) T.euclidean_gap

end QGCT.TensorPricing.Sites
