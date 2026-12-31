module

public import QGCT.Chirality.Parseval

/-!
# Signed power carried by each occupied port
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Interferometer QGCT.Tomography

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {K : ℕ}

def atWord (v : Word) : Hilbert →ₗ[ℂ] ℂ where
  toFun u := u v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (z : Word → Circle) (c : Fin K → ℂ)

theorem stays (v : Word) (m : ℕ) :
    run (device z) (input ()) (turn m) (true::v) = 0 := by
  induction m with
  | zero => exact Interferometer.second v
  | succ m ih =>
    rw [turn,run,run,apply_false,apply_true,swap_twice,ih,mul_zero]

theorem unoccupied (v : Word) : packet (device z) (input ()) c (true::v) = 0 := by
  change atWord (true::v) _ = _
  rw [packet,map_sum]
  apply sum_eq_zero
  intro m _
  rw [map_smul]
  change _ • run (device z) (input ()) (turn m.val) (true::v) = _
  rw [stays,smul_zero]

theorem amplitude (v : Word) :
    coord v (packet (device z) (input ()) c) = evaluate c (z v) * Interferometer.scale v := by
  rw [packet,map_sum,evaluate,sum_mul]
  apply sum_congr rfl
  intro m _
  rw [map_smul,rotate,smul_eq_mul,← mul_assoc]
  exact congrArg _ (Interferometer.first v)

def part (x : Hilbert) (v : Word) : ℝ :=
  (⟪x v,motion (device z) x v⟫_ℂ).im

theorem row (x : Hilbert) (v : Word) :
    part z x (false::v) = ‖coord v x‖^2 * (z v : ℂ).im := by
  have he : motion (device z) x (false::v) = (z v:ℂ) * x (false::v) := by
    change (device z).op false ((device z).op true x) (false::v) = _
    simp [apply_false,apply_true,Comparison.flip,Interferometer.twist]
  change (⟪x (false::v),motion (device z) x (false::v)⟫_ℂ).im =
    ‖x (false::v)‖^2 * (z v:ℂ).im
  rw [he,RCLike.inner_apply,mul_comm (z v:ℂ),mul_right_comm,Complex.mul_conj',
    ← Complex.ofReal_pow,Complex.im_ofReal_mul]

theorem positive_parts (hz : ∀ v, 0 ≤ (z v:ℂ).im) (w : Word) :
    0 ≤ part z (packet (device z) (input ()) c) w := by
  let x := packet (device z) (input ()) c
  cases w with
  | nil =>
    have he : motion (device z) x [] = x [] := by
      change (device z).op false ((device z).op true x) [] = _
      simp [apply_false,apply_true,Interferometer.twist]
    change 0 ≤ (⟪x [],motion (device z) x []⟫_ℂ).im
    rw [he,RCLike.inner_apply,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_im]
  | cons b v =>
    cases b with
    | false => rw [row]; exact mul_nonneg (sq_nonneg _) (hz v)
    | true => simp [part,unoccupied]

end QGCT.Chirality
