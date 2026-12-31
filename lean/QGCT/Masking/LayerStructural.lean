module

public import QGCT.Masking.LayerAlign

/-!
# A degree bound for the residual after translation

Agreement through order d gives a translate for which the XOR has
degree at most n−d. No degree hypothesis is made on either input.
An integer lift of each difference gains one factor of two in all
Walsh coefficients.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise Rigidity

namespace Layers

variable {n d r : ℕ} {q : BitString n → ℤ} {f g : BooleanFunction n}

def transform (q : BitString n → ℤ) (w : BitString n) := ∑ x, q x * chi w x

theorem transform_inverse (q : BitString n → ℤ) (x : BitString n) :
    ∑ w, transform q w * chi w x = (2:ℤ)^n * q x := by
  simp only [transform,sum_mul]
  rw [sum_comm]
  have he (y) : ∑ w, q y * chi w y * chi w x =
      q y * (if y = x then (2:ℤ)^n else 0) := by
    rw [← orthogonality,mul_sum]
    exact sum_congr rfl fun w _ => by rw [chi_comm w y,chi_comm w x,mul_assoc]
  simp [he,mul_ite]
  rw [mul_comm]

def step (q : BitString n → ℤ) (v x : BitString n) := q (shift v x) - q x

theorem transform_diff (q : BitString n → ℤ) (v w : BitString n) :
    transform (step q v) w = transform q w * (chi w v - 1) := by
  simp only [transform,step,sub_mul,sum_sub_distrib,mul_sub,mul_one]
  congr 1
  rw [sum_mul]
  apply Fintype.sum_equiv (Rigidity.translate v)
  intro x
  rw [translate_apply,chi_shift,mul_assoc,mul_right_comm (chi w v),chi_mul_self,one_mul]

def Tracks (q : BitString n → ℤ) (f : BooleanFunction n) :=
  ∀ x, (4:ℤ) ∣ q x - (if f x then 2 else 0)

theorem Tracks.diff (h : Tracks q f) (v : BitString n) :
    Tracks (step q v) (Noise.diff f v) := by
  intro x
  have hv := h (shift v x)
  have hx := h x
  unfold step Noise.diff combine translates
  cases hf : f x <;> cases hg : f (shift v x) <;> simp [hf,hg] at hx hv ⊢ <;> omega

theorem Tracks.low (h : Tracks q f) (hw : ∀ w, (2:ℤ)^(d+1) ∣ transform q w)
    (hr : n < d+r) : Low r f := by
  induction r generalizing f q d with
  | zero =>
    intro x
    have hh : (2:ℤ)^(n+2) ∣ (2:ℤ)^n * q x := by
      rw [← transform_inverse]
      exact dvd_sum fun w _ => dvd_mul_of_dvd_left
        ((pow_dvd_pow _ (by omega : n+2 ≤ d+1)).trans (hw w)) _
    rw [pow_add,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^n ≠ 0)] at hh
    have hv : (4:ℤ) ∣ q x := hh
    have hu := h x
    cases he : f x
    · rfl
    rw [he,ite_eq_left rfl] at hu
    omega
  | succ r ih =>
    intro v
    apply ih (d := d+1) (h.diff v) _ (by omega)
    intro w
    rw [transform_diff,pow_succ _ (d+1)]
    apply mul_dvd_mul (hw _)
    rcases sq_eq_one_iff.mp (chi_sq w v) with he|he <;> rw [he] <;> decide

theorem transform_low (hw : ∀ w, (2:ℤ)^(d+1) ∣ coeff f w - coeff g w)
    (hr : n < d+r) : Low r (combine f g) := by
  let q (x : BitString n) := zs (f x) - zs (g x)
  have ht : Tracks q (combine f g) := by
    intro x
    unfold q combine
    cases f x <;> cases g x <;> decide
  apply ht.low _ hr
  intro w
  simpa only [transform,q,sub_mul,sum_sub_distrib,coeff] using hw w

end Layers

variable {n d r : ℕ} {f g : BooleanFunction n}

theorem Agreement.low_residual (h : Agreement f g d) (hr : n < d+r) :
    ∃ a : BitString n, Low r (combine f (translates g a)) := by
  obtain ⟨a,ha⟩ := spectral_congruence h
  exact ⟨a,Layers.transform_low ha hr⟩

theorem Agreement.low (h : Agreement f g d) (hg : Low (r+1) g) (hr : n < d+r) :
    Low r (combine f g) := by
  obtain ⟨a,ha⟩ := h.low_residual hr
  have hh := ha.add (hg a)
  have he : combine (combine f (translates g a)) (diff g a) = combine f g := by
    funext x
    simp only [combine,diff]
    cases translates g a x <;> simp
  rwa [he] at hh

end QGCT.Masking
