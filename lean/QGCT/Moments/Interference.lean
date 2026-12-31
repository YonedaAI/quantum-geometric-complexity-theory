module

public import QGCT.Moments.Experiment

/-!
# Interference with a shared translation register

The translation register is kept, and k signed copies use the same
translation. Project the sample registers onto the uniform ray. This
directly measures the even response divided by 2^n m^(2k). The
experiment uses no efficient state-preparation hypothesis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Cslib
open QGCT.Quantum QGCT.Masking

namespace QGCT.Moments

section Average

variable {A B : Type*} [Fintype A] [Fintype B]

abbrev Space (A B : Type*) [Fintype A] [Fintype B] := EuclideanSpace ℂ (A × B)

/-- Retain the first register and select the uniform ray on the second. -/
def uniformRay (A B : Type*) [Fintype A] [Fintype B] :
    Space A B →ₗ[ℂ] Space A B where
  toFun x := WithLp.toLp 2 fun t => (∑ b, x (t.1,b)) / Fintype.card B
  map_add' x y := by
    apply PiLp.ext
    intro t
    simp [sum_add_distrib,add_div]
  map_smul' c x := by
    apply PiLp.ext
    intro t
    simp [← Finset.mul_sum,mul_div_assoc]

@[simp] theorem uniformRay_apply (x : Space A B) (t : A × B) :
    uniformRay A B x t = (∑ b, x (t.1,b)) / Fintype.card B := rfl

theorem uniformRay_projection (A B : Type*) [Fintype A] [Fintype B] [Nonempty B] :
    (uniformRay A B).IsSymmetricProjection := by
  constructor
  · change uniformRay A B * uniformRay A B = uniformRay A B
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro t
    have h : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mul_apply_eq_comp, uniformRay_apply, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp [RCLike.inner_apply,← Finset.sum_mul,← Finset.mul_sum]
    ring

theorem projection_prob {P : Space A B →ₗ[ℂ] Space A B} (h : P.IsSymmetricProjection)
    (x : Space A B) : prob P x = ‖P x‖^2 := by
  have he := h.isSymmetric x (P x)
  rw [show P (P x) = P x from DFunLike.congr_fun h.isIdempotentElem x] at he
  exact (congrArg Complex.re he.symm).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem uniformRay_effect (A B : Type*) [Fintype A] [Fintype B] [Nonempty B] :
    IsEffect (uniformRay A B) := by
  intro x
  let P := uniformRay A B
  have h := uniformRay_projection A B
  rw [projection_prob h]
  refine ⟨sq_nonneg _,?_⟩
  have he := h.isSymmetric x (P x)
  rw [show uniformRay A B (P x) = P x from DFunLike.congr_fun h.isIdempotentElem x] at he
  have hl := norm_inner_le_norm x (P x) (𝕜 := ℂ)
  rw [← he] at hl
  change ‖inner ℂ (P x) (P x)‖ ≤ _ at hl
  rw [← inner_self_re_eq_norm,inner_self_eq_norm_sq] at hl
  change ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2
  nlinarith [sq_nonneg (‖x‖ - ‖P x‖)]

end Average

namespace Probe

variable {n m k : ℕ} (D : Probe n m) (g : BooleanFunction n)

def amplitude (n m k : ℕ) := Real.sqrt (1 / ((2:ℝ)^n * m^k))

def state (k : ℕ) : EuclideanSpace ℂ (Trials n m k) :=
  WithLp.toLp 2 fun x => ((D.tone g x * amplitude n m k : ℝ) : ℂ)

@[simp] theorem state_apply (x : Trials n m k) :
    D.state g k x = ((D.tone g x * amplitude n m k : ℝ) : ℂ) := rfl

theorem amplitude_sq (n m k : ℕ) : amplitude n m k ^ 2 = 1 / ((2:ℝ)^n*m^k) :=
  Real.sq_sqrt (by positivity)

theorem state_norm (k : ℕ) (hm : 0 < m) : ‖D.state g k‖ = 1 := by
  have h : ‖D.state g k‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [state_apply,Complex.norm_real,Real.norm_eq_abs,abs_mul,tone_abs,one_mul,
      sq_abs,amplitude_sq, sum_const, card_univ, trials_card, nsmul_eq_mul]
    push_cast
    field_simp
  nlinarith [norm_nonneg (D.state g k)]

def interference (k : ℕ) :=
  prob (uniformRay (BitString n) (Fin k → Fin m)) (D.state g k)

theorem projected (a : BitString n) (v : Fin k → Fin m) :
    uniformRay _ _ (D.state g k) (a,v) =
      (((∑ t, sign (D.label t)*sign (g (shift a (D.row t))))^k *
        amplitude n m k / (m:ℝ)^k : ℝ) : ℂ) := by
  rw [uniformRay_apply, Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  simp only [state_apply, ← Complex.ofReal_sum, ← sum_mul, D.gain_power g k a]
  push_cast
  rfl

theorem interference_formula (hm : 0 < m) :
    D.interference g k = D.gain g k / ((2:ℝ)^n*m^(2*k)) := by
  let _ : Nonempty (Fin k → Fin m) := ⟨fun _ => ⟨0,hm⟩⟩
  rw [interference, projection_prob (uniformRay_projection _ _), EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type,D.gain_expansion, Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  simp only [D.projected,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,
    amplitude_sq,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [mul_comm 2 k,pow_mul,pow_mul]
  field_simp

theorem below_interference (hm : 0 < m) :
    D.Below g k ↔ 2*(2:ℝ)^n*D.interference g k < 1 := by
  rw [D.interference_formula g hm, mul_div_assoc', div_lt_iff₀ (by positivity)]
  unfold Below
  rw [one_mul,mul_comm 2 ((2:ℝ)^n),mul_assoc]
  exact (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<2^n)).symm

end Probe
end QGCT.Moments
