module

public import QGCT.Masking.WeightedTransfer

/-!
# Conditioning on the square of a Walsh projection

A spectrum of size r gives a weighting whose mass divided by its
value at the origin is exactly 2^n/r. Two extra slots of the original
sign tensor determine every weighted moment for this conditioning.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Rigidity

namespace Weighted

variable {n k m B : ℕ} {f g : BooleanFunction n}

def linear (c : BitString n → ℝ) (f : BooleanFunction n) (a : BitString n) : ℝ :=
  ∑ x, c x * sign (f (shift a x))

def square (c : BitString n → ℝ) (f : BooleanFunction n) (a : BitString n) : ℝ :=
  (linear c f a)^2

theorem square_entry (c : BitString n → ℝ) (f : BooleanFunction n)
    (xs : Fin m → BitString n) :
    entry f (square c f) xs = ∑ x, ∑ y, c x * c y * moment f (Fin.cons x (Fin.cons y xs)) := by
  simp only [entry,square,linear,sq,moment,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem equal_square (h : EvenAgreement f g (k+1)) (c : BitString n → ℝ) :
    Equal f g (square c f) (square c g) (2*k) := by
  have hh (ℓ : ℕ) (hl : ℓ = 2*(k+1)) (ys : Fin ℓ → BitString n) :
      moment f ys = moment g ys := by subst ℓ; exact h _
  intro xs
  rw [square_entry,square_entry]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    congrArg (_ * ·) (hh _ (by omega) _)

theorem square_mass_eq (h : EvenAgreement f g (k+1)) (c : BitString n → ℝ) :
    ∑ a, square c f a = ∑ a, square c g a := by
  have hh : EvenAgreement f g (0+1) := by
    intro xs
    rw [← zmoment_cast,← zmoment_cast,lower_zmoment h (by omega) (even_two_mul 1)]
  simpa [entry] using
    equal_square hh c (fun _ : Fin 0 => origin n)

/-- Coefficients for a linear combination of all translated sign columns. -/
def kernel (f : BooleanFunction n) (x : BitString n) : ℝ :=
  ∑ w ∈ spectrum f, (chi w x : ℝ) / coeff f w

theorem kernel_value (f : BooleanFunction n) (a : BitString n) :
    linear (kernel f) f a = ∑ w ∈ spectrum f, (chi w a : ℝ) := by
  simp only [linear,kernel,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  have hc : (coeff f w : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ((Rigidity.mem_spectrum _ _).mp hw)
  have ht := congrArg (fun z : ℤ => (z:ℝ)) (coeff_translate f w a)
  push_cast at ht
  simp only [zs_cast] at ht
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [div_eq_iff hc,mul_comm (chi w a : ℝ),← ht]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem kernel_origin (f : BooleanFunction n) :
    square (kernel f) f (origin n) = ((spectrum f).card : ℝ)^2 := by
  have ho (w : BitString n) : chi w (origin n) = 1 := chi_origin _
  simp [square,kernel_value,ho]

theorem kernel_mass (f : BooleanFunction n) :
    ∑ a, square (kernel f) f a = (2:ℝ)^n * (spectrum f).card := by
  have he (v w : BitString n) :
      ∑ a, (chi v a : ℝ) * chi w a = if v = w then (2:ℝ)^n else 0 := by
    exact_mod_cast orthogonality v w
  simp only [square,kernel_value,sq,sum_mul,mul_sum]
  rw [sum_comm]
  have hh (v : BitString n) (hv : v ∈ spectrum f) :
      ∑ a, ∑ w ∈ spectrum f, (chi w a : ℝ) * chi v a = (2:ℝ)^n := by
    rw [sum_comm]
    simp [he,hv]
  rw [sum_congr rfl hh]
  simp [mul_comm]

theorem spectrum_majority (h : EvenAgreement f g (k+1)) (hB : 0 < B) (hk : 0 < k)
    (hr : 2^n ≤ B^(2*k) * (spectrum f).card)
    {H : BooleanFunction n → Prop} (hg : H g) :
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f := by
  have hp : 0 < (spectrum f).card := by
    by_contra! hz
    have he : 0 < 2^n := by positivity
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hr
    omega
  apply (equal_square h (kernel f)).majority hB hk (fun _ => sq_nonneg _)
    (fun _ => sq_nonneg _) _ _ hg
  · rw [kernel_origin]
    positivity
  rw [← square_mass_eq h,kernel_mass,kernel_origin,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

end Weighted

end QGCT.Masking
