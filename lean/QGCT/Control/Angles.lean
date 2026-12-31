module

public import QGCT.Control.Mix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# From local rotations to every special unitary
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

def tilt (x : ℝ) := frame (Real.cos x) (Real.sin x)

theorem tilt_special (x : ℝ) : Special (tilt x) := by
  apply frame_special
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]

theorem tilt_add (x y : ℝ) : tilt x * tilt y = tilt (x+y) := by
  apply Special.unique ((tilt_special x).mul (tilt_special y)) (tilt_special _)
  · simp only [Matrix.mul_apply,Fin.sum_univ_two]
    simp only [tilt,frame,of_apply,cons_val_zero,cons_val_one,Complex.conj_ofReal]
    simp only [Real.cos_add,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  · simp only [Matrix.mul_apply,Fin.sum_univ_two]
    simp only [tilt,frame,of_apply,cons_val_zero,cons_val_one,Complex.conj_ofReal]
    simp only [Real.sin_add,Complex.ofReal_mul,Complex.ofReal_add]
    ring

theorem tilt_pow (x : ℝ) (n : ℕ) : tilt x ^ n = tilt (n*x) := by
  induction n with
  | zero => simp [tilt,show frame 1 0 = 1 from axis_one]
  | succ n ih => rw [pow_succ,ih,tilt_add,Nat.cast_succ,add_mul,one_mul]

variable {S : Submonoid Spin} {Q : Spin}

def Universal (S : Submonoid Spin) := ∀ A : Spin, Special A → A ∈ S

theorem all_tilts {δ : ℝ} (hd : 0 < δ) (h : ∀ A : Spin, Special A → ‖A 0 1‖ ≤ δ → A ∈ S)
    (x : ℝ) : tilt x ∈ S := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|x| / δ)
  have hp : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hd.le).trans_lt hn
  have he : ‖tilt (x/n) 0 1‖ ≤ δ := by
    change ‖(↑(Real.sin (x/n)):ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact ((div_lt_iff₀ hd).mp hn).le
  have hm := S.pow_mem (h _ (tilt_special _) he) n
  rwa [tilt_pow,mul_div_cancel₀ _ hp.ne'] at hm

theorem ContainsAxis.universal (h : ContainsAxis S) (hq : Qᴴ * Q = 1)
    (hm : Q ∈ S) (hi : Qᴴ ∈ S) (hp : 0 < spread Q) : Universal S := by
  intro A ha
  have hu : ‖A 0 1‖ ≤ 1 := by nlinarith [ha.unit,sq_nonneg ‖A 0 0‖]
  have hl := norm_nonneg (A 0 1)
  apply h.move (tilt_special (Real.arcsin ‖A 0 1‖)) ha _
    (all_tilts hp (fun _ => h.near hq hm hi hp) _)
  simp [tilt,frame,Real.sin_arcsin (by linarith : -1 ≤ ‖A 0 1‖) hu]

end QGCT.Control
