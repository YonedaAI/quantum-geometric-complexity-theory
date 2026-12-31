module

public import QGCT.Contextual.Walsh
public import QGCT.Contextual.Overlap

/-!
# Spectral bound for the projection incidence test

Walsh orthogonality is used on operators as vectors. The resulting
inequality depends on the sum of ranks, and has no ambient dimension
factor. All signs and constants are real even in the complex case.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Module Finset

namespace QGCT.Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {d : ℕ} (A B : BitString d → End 𝕜 H)

def walshOp (b : BitString d) : End 𝕜 H := ∑ a, (sign a b : 𝕜) • A a

theorem walsh_symm (hA : ∀ a, (A a).IsSymmetricProjection) (b : BitString d) :
    (walshOp A b).IsSymmetric := by
  intro x y
  simp only [walshOp, LinearMap.sum_apply, sum_inner, _root_.inner_sum]
  apply sum_congr rfl
  intro a _
  exact ((hA a).isSymmetric.smul (by simp : (starRingEnd 𝕜) (sign a b : 𝕜) = (sign a b : 𝕜))) x y

theorem walsh_left (b : BitString d) (R : End 𝕜 H) :
    tr (walshOp A b * R) = ∑ a, sign a b * tr (A a * R) := by
  simp only [walshOp, sum_mul, smul_mul_assoc, tr_sum, tr_smul]

theorem walsh_right (b : BitString d) (R : End 𝕜 H) :
    tr (R * walshOp A b) = ∑ a, sign a b * tr (R * A a) := by
  simp only [walshOp, mul_sum, mul_smul_comm, tr_sum, tr_smul]

theorem walsh_energy (hA : ∀ a, (A a).IsSymmetricProjection) :
    ∑ b, tr (walshOp A b * walshOp A b) = (2:ℝ)^d * ∑ a, tr (A a) := by
  simp_rw [walsh_left A]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro a _
  simp_rw [walsh_right A, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, orthogonal]
  simp [ite_mul, (hA a).isIdempotentElem.eq]

variable [FiniteDimensional 𝕜 H]

theorem mixing (hA : ∀ a, (A a).IsSymmetricProjection) (hB : ∀ b, (B b).IsSymmetricProjection)
    (r : ℝ) :
    2*r*(∑ b, ∑ a, sign a b * tr (A a * B b)) ≤
      (2:ℝ)^d * ∑ a, tr (A a) + r^2 * ∑ b, tr (B b) := by
  have h := sum_le_sum (s := univ) fun b _ => tr_young (walsh_symm A hA b) (hB b) r
  rw [← mul_sum, sum_add_distrib, walsh_energy A hA, ← mul_sum] at h
  simpa only [walsh_left A] using h

theorem signed_lower
    (hB : ∀ b, (B b).IsSymmetricProjection) {L : ℝ} (hL : 0 ≤ L)
    (incident : ∀ a b, sign a b = 1 → (2/3:ℝ) * tr (B b) ≤ tr (A a * B b))
    (outside : ∀ a b, sign a b = -1 → tr (A a * B b) ≤ (5/8:ℝ) * tr (B b) + 10*L)
    (b : BitString d) :
    2^d * (tr (B b)/48 - 10*L) ≤ ∑ a, sign a b * tr (A a * B b) := by
  have h (a) : tr (B b)/48 - 10*L + sign a b * (31/48*tr (B b)) ≤
      sign a b * tr (A a * B b) := by
    rcases sign_cases a b with ht | ht
    · rw [ht]
      linarith only [incident a b ht,hL]
    · rw [ht]
      linarith only [outside a b ht]
  have hu := sum_le_sum (s := univ) fun a _ => h a
  rw [sum_add_distrib, sum_size, ← sum_mul] at hu
  have he : 0 ≤ ∑ a, sign a b := by
    simp_rw [sign_comm _ b]
    exact sign_sum b
  exact le_trans (le_add_of_nonneg_right (mul_nonneg he
    (mul_nonneg (by norm_num) (tr_nonneg (hB b))))) hu

end QGCT.Contextual
