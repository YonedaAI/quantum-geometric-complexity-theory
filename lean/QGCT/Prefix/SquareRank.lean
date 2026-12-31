module

public import QGCT.Prefix.Factor
public import QGCT.Factorization.Quadratic

/-!
# An explicit squared logarithm for the rank of every noisy cutoff table
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Factorization Matrix

theorem square_rank {ε : ℝ} {A : Matrix (Fin (c+1)) (Fin (m+1)) ℝ}
    (ha : Accurate ε (grid D c m ℝ) A) (e : 0 ≤ ε) (he : ε < 1/2)
    {d k : ℕ} (hd : 2*ε < d*(1/2-ε))
    (hk : 2 * radix d ^ k ≤ (seen D c m).card) :
    (k*(1/2-ε))^2 ≤ 128*(1+ε)^2*A.rank := by
  obtain ⟨r,s,h⟩ := triangular D c m ℝ
  have hL (i j : seen D c m) : |A (r i) (s j)| ≤ 1+ε := by
    have hu := abs_le.mp (ha (r i) (s j))
    rw [h] at hu
    rw [abs_le]
    split at hu <;> constructor <;> linarith
  have ht (i j : seen D c m) (hl : i < j) :
      |A (r i) (s j)| ≤ ε ∧ 1-ε ≤ A (r j) (s i) := by
    have hl₁ := ha (r i) (s j)
    have hl₂ := ha (r j) (s i)
    rw [h,ite_eq_right hl.not_ge,sub_zero] at hl₁
    rw [h,ite_eq_left hl.le,abs_le] at hl₂
    exact ⟨hl₁,by linarith⟩
  have hs : (A.submatrix r s).rank ≤ A.rank :=
    rank_submatrix_le_of_finite_width _ _ _
  exact (quadratic (k:=k) (A.submatrix r s) (by positivity : 0 < 1+ε) hL ht
    hd (by linarith) (by linarith) (by simpa using hk)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity))
end QGCT.Prefix
