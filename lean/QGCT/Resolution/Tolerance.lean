module

public import QGCT.Resolution.Focus

/-!
# Recovering a heavy phase at a dyadic error budget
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

def tol (n : ℕ) : ℝ := 3/4 * mass (2*n)

theorem tol_pos (n : ℕ) : 0 < tol n := mul_pos (by norm_num) (mass_pos _)

theorem tol_le (n : ℕ) : tol n ≤ 1 := by
  have hp : mass (2*n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold tol
  linarith

theorem Close.symm {A : Experiment E} {B : Experiment F} {x : E} {y : F} {ε : ℝ} {N : ℕ}
    (h : Close A B x y ε N) : Close B A y x ε N :=
  fun w hw => (norm_sub_rev _ _).le.trans (h w hw)

theorem margin {n j : ℕ} (hj : j ≤ 2*n) :
    ((1/2:ℝ)^(n+3))^2 * 2 + tol n < mass j := by
  have h : mass (2*n) ≤ mass j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hj 1)
  have he : ((1/2:ℝ)^(n+3))^2 = mass (2*n) * (1/2:ℝ)^5 := by
    rw [mass,← pow_mul,← pow_add]
    congr 1
    omega
  rw [he,tol]
  linarith [mass_pos (2*n)]

theorem must_hit [FiniteDimensional ℂ E] {z : Word → Circle} {B : Experiment E} {x : E}
    {K n j : ℕ} (hK : 0 < K) (hj : j ≤ 2*n)
    (h : Close (device z) B (input ()) x (tol n) (4*K*(n+3))) :
    Hits B K (z (word j)) := by
  by_contra hn
  have hh := h.symm.energy
  rw [input,unit_state,one_pow] at hh
  have hx : ‖x‖^2 ≤ 2 := by linarith [tol_le n]
  have hb := decay hK hn x (n+3)
  have hc := h.repeated (z (word j)) hK (n+3)
  exact (margin hj).not_ge (((peak z j hK (n+3)).trans hc).trans
    (add_le_add_left (hb.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))) _))

end QGCT.Resolution
