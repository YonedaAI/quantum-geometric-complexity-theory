module

public import QGCT.Resolution.Count

/-!
# The addressed coordinate survives every resonant filter
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable (z : Word → Circle)

def coord (v : Word) : Hilbert →ₗ[ℂ] ℂ where
  toFun u := u (false::v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rotate (x : Hilbert) (v : Word) (n : ℕ) :
    coord v (run (device z) x (turn n)) = (z v : ℂ)^n * coord v x := by
  induction n with
  | zero => simp [turn,run]
  | succ n ih =>
    rw [turn,run,run,pow_succ',mul_assoc,← ih]
    change (device z).op false ((device z).op true _) (false::v) =
      (z v:ℂ) * run (device z) x (turn n) (false::v)
    simp [apply_false,apply_true,Comparison.flip,Interferometer.twist]

variable {K : ℕ}

theorem pass (x : Hilbert) (v : Word) (hK : 0 < K) :
    coord v (select (device z) (z v) K x) = coord v x := by
  rw [select,linear,blend]
  simp only [rotate,smul_eq_mul,← mul_assoc,← Finset.sum_mul]
  change response (z v) (z v) K * coord v x = _
  rw [at_center _ _ hK,one_mul]

theorem retained (v : Word) (hK : 0 < K) (m : ℕ) :
    coord v (cascade (device z) (z v) K (input ()) m) = scale v := by
  induction m with
  | zero => exact Interferometer.first v
  | succ m ih => rw [cascade,pass z _ _ hK,ih]

theorem peak (j : ℕ) (hK : 0 < K) (m : ℕ) :
    mass j ≤ ‖cascade (device z) (z (word j)) K (input ()) m‖^2 := by
  have h := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0)
    (cascade (device z) (z (word j)) K (input ()) m) (false::word j)
  change ‖coord (word j) _‖ ≤ _ at h
  rw [retained z _ hK m,scale,index_word,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  exact (Real.sqrt_le_iff.mp h).2

end QGCT.Resolution
