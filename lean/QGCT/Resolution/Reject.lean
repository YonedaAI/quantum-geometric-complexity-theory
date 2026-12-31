module

public import QGCT.Resolution.Mix

/-!
# Exact rejection of one eigenvector with unchanged target amplitude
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

variable (z t : Circle) (m : ℕ) {c : ℝ}

theorem ratio_twice :
    ((↑(ratioAt z t m):ℂ)^2) = weight z (2*m) * (t:ℂ)^(2*m) := by
  rw [← ratio_eq,ratioAt,ratioAt,mul_comm 2 m,pow_mul,Circle.coe_pow,Circle.coe_pow,Circle.coe_pow]

theorem reject (A : Experiment E) {u : E} (hu : motion A u = (t:ℂ) • u)
    (he : 1 + (c:ℂ) * (ratioAt z t m:ℂ) + (ratioAt z t m:ℂ)^2 = 0) (v : E) :
    ⟪u,notch A z m c v⟫_ℂ = 0 := by
  rw [ratio_twice,ratio_eq] at he
  simp only [notch,mix,inner_smul_right,inner_add_right,phase_word A hu,pow_zero,one_mul]
  rw [show ⟪u,v⟫_ℂ + (c:ℂ) * weight z m * ((t:ℂ)^m * ⟪u,v⟫_ℂ) +
    weight z (2*m) * ((t:ℂ)^(2*m) * ⟪u,v⟫_ℂ) =
    (1 + c * (weight z m * (t:ℂ)^m) + weight z (2*m) * (t:ℂ)^(2*m)) * ⟪u,v⟫_ℂ by ring,
    he,zero_mul,mul_zero]

theorem notch_pass (a : Word → Circle) (v : Word) (x : Hilbert) (hc : 0 ≤ c) :
    coord v (notch (device a) (a v) m c x) = coord v x := by
  have hh (j : ℕ) : weight (a v) j * (a v:ℂ)^j = 1 := by
    rw [weight,← mul_pow,inv_mul_cancel₀ (Circle.coe_ne_zero _),one_pow]
  rw [notch,mix_linear,mix]
  simp only [smul_eq_mul,rotate,pow_zero,one_mul,← mul_assoc,hh]
  have hp : (↑(2+c) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  apply mul_left_cancel₀ hp
  rw [mul_inv_cancel_left₀ hp,Complex.ofReal_add,Complex.ofReal_ofNat]
  have he := congrArg (fun y => (c:ℂ)*y*coord v x) (hh m)
  rw [← mul_assoc] at he
  rw [he]
  ring

theorem notch_mem (A : Experiment E) (W : Submodule ℂ E)
    (hi : ∀ v ∈ W, motion A v ∈ W) {y : E} (hy : y ∈ W) :
    notch A z m c y ∈ W := by
  have hr (j : ℕ) : run A y (turn j) ∈ W := by
    induction j with
    | zero => exact hy
    | succ j ih => exact hi _ ih
  exact W.smul_mem _ (W.add_mem (W.add_mem hy (W.smul_mem _ (hr m)))
    (W.smul_mem _ (hr (2*m))))

end QGCT.Resolution
