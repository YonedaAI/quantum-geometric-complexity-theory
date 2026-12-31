module

public import QGCT.Cycles.SatAnchorInversion

/-!
# The rank of the matrix of marked Frobenius coefficients

At the first visible control width, the entire coefficient matrix
has exactly the rank of the embedded verifier's incidence matrix.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

open QGCT.Langlands.Arithmetic
variable {m : ℕ}

def incidence (K : Type*) [Field K] (B : Description) (m : ℕ) :
    Matrix (BitString m) (BitString m) K :=
  .of fun x w => if rows B m x w then 1 else 0

def characters (m : ℕ) : Matrix (BitString m) (Finset (Fin m)) ℂ :=
  .of fun x S => walsh x S

theorem transform (B : Description) (S T : Finset (Fin m)) :
    ((characters m).transpose * incidence ℂ B m * characters m) S T = moment B S T := by
  simp only [moment,positives,sum_filter,Fintype.sum_prod_type,Matrix.mul_apply,
    Matrix.transpose_apply,characters,incidence,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro v _
  split <;> simp

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


def gaps (B : Description) (m : ℕ) : Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ :=
  .of fun S T => gap h s t B univ S T

theorem matrix_forward (B : Description) (m : ℕ) :
    gaps h s t B m = ((Nat.card k : ℂ) * (2:ℂ)^(m+1)) •
      ((characters m).transpose * incidence ℂ B m * characters m) := by
  ext S T
  simp only [gaps,Matrix.of_apply,gap_exact,ite_true,Matrix.smul_apply,smul_eq_mul,
    transform,mul_assoc]

theorem matrix_reverse (B : Description) (m : ℕ) :
    characters m * gaps h s t B m * (characters m).transpose =
      ((Nat.card k : ℂ) * (2:ℂ)^(3*m+1)) • incidence ℂ B m := by
  ext x w
  have hs (T : Finset (Fin m)) :
      (characters m * gaps h s t B m) x T = inputGap h s t B x T := by
    simp only [Matrix.mul_apply,characters,gaps,Matrix.of_apply,inputGap]
    apply sum_congr rfl
    exact fun S _ => mul_comm _ _
  rw [Matrix.mul_apply]
  simp only [hs]
  simp only [Matrix.transpose_apply,characters,Matrix.of_apply,row_identity,incidence,
    Matrix.smul_apply,smul_eq_mul]
  split <;> simp

theorem scale_le {I J : Type*} [Fintype I] [Fintype J] (c : ℂ) (A : Matrix I J ℂ) :
    (c • A).rank ≤ A.rank := by
  simpa only [Matrix.smul_mul,Matrix.one_mul] using Matrix.rank_mul_le_right (c • (1 : Matrix I I ℂ)) A

theorem rank_gaps (B : Description) (m : ℕ) :
    (gaps h s t B m).rank = (incidence ℂ B m).rank := by
  apply le_antisymm
  · rw [matrix_forward]
    exact (scale_le ..).trans
      ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..))
  have hn : (Nat.card k : ℂ) * (2:ℂ)^(3*m+1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (by norm_num)
  have hr := scale_le (((Nat.card k : ℂ) * (2:ℂ)^(3*m+1))⁻¹)
    (characters m * gaps h s t B m * (characters m).transpose)
  rw [matrix_reverse,inv_smul_smul₀ hn,← matrix_reverse h s t] at hr
  exact hr.trans ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..))

end Anchor

end PrefixGeometry

end QGCT.Cycles
