module

public import QGCT.Masking.QueryPairsEnergy

/-!
# A separation lemma for symmetric leading coefficients

If A vanishes on repeated coordinates and has zero switch sum
on every separated system of translated pairs, A must vanish as
soon as the number of translations exceeds 2^k k².
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical

namespace Coherent.Pairs

variable {n k : ℕ}

def screen (A : Tuple n k → ℝ) (a : BitString n) (x : Tuple n k) :=
  if Separated a x then 0 else A x

def Strong (n k : ℕ) := 2^k*k^2 < 2^n

theorem Strong.mono {t : ℕ} (h : Strong n k) (ht : t ≤ k) : Strong n t :=
  (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht)
    (Nat.pow_le_pow_left ht _)).trans_lt h

variable {A : Tuple n k → ℝ}

theorem screen_bound (hA : ∀ x, ¬ Function.Injective x → A x = 0) :
    ∑ a, ∑ x, screen A a x ^ 2 ≤ (k:ℝ)^2 * ∑ x, A x ^ 2 := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : Function.Injective x
  · let S := univ.filter (fun a => ¬ Separated a x)
    have he : ∑ a, screen A a x^2 = #S * A x^2 := by
      calc
        _ = ∑ a ∈ S, A x^2 := by
          rw [sum_filter]
          apply sum_congr rfl
          intro a _
          by_cases hh : Separated a x <;> simp [screen,hh]
        _ = _ := by simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast exceptional hx : (#S:ℝ) ≤ (k:ℝ)^2)
      (sq_nonneg _)
  simp [screen,hA x hx]

theorem screened (h : ∀ a x, Separated a x → ∑ e, A (move a e x) = 0) :
    ∑ e, corr A e = ∑ a : BitString n, ∑ e : BitString k,
      ∑ x, screen A a x * screen A a (move a e x) := by
  unfold corr
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm,sum_comm (s := (univ : Finset (BitString k)))]
  apply sum_congr rfl
  intro x _
  by_cases hx : Separated a x
  · rw [← mul_sum,h a x hx]
    simp [screen,hx]
  simp only [screen,hx,separated_move,↓reduceIte]

theorem corr_upper (hA : ∀ x, ¬ Function.Injective x → A x = 0)
    (h : ∀ a x, Separated a x → ∑ e, A (move a e x) = 0) :
    ∑ e, corr A e ≤ (2:ℝ)^k * k^2 * ∑ x, A x^2 := by
  rw [screened h,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (screen_bound hA) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  calc
    _ ≤ ∑ _ : BitString k, ∑ x, screen A a x^2 :=
      sum_le_sum (fun e _ => correlation_le (screen A a) a e)
    _ = _ := by simp

theorem zero (hn : Strong n k) (hA : ∀ x, ¬ Function.Injective x → A x = 0)
    (h : ∀ a x, Separated a x → ∑ e, A (move a e x) = 0) (x : Tuple n k) : A x = 0 := by
  by_contra hx
  have hp : 0 < ∑ x, A x^2 := lt_of_lt_of_le (sq_pos_of_ne_zero hx)
    (single_le_sum (fun y _ => sq_nonneg (A y)) (mem_univ x))
  have hh : (2:ℝ)^k * k^2 < 2^n := by unfold Strong at hn; exact_mod_cast hn
  exact (mul_lt_mul_of_pos_right hh hp).not_ge ((corr_lower A).trans (corr_upper hA h))

theorem complex_zero (hn : Strong n k) {B : Tuple n k → ℂ}
    (hb : ∀ x, ¬ Function.Injective x → B x = 0)
    (h : ∀ a x, Separated a x → ∑ e, B (move a e x) = 0) (x : Tuple n k) : B x = 0 := by
  have he (a y) (hy : Separated a y) : ∑ e, (B (move a e y)).re = 0 := by
    rw [← Complex.re_sum,h a y hy,Complex.zero_re]
  have hi (a y) (hy : Separated a y) : ∑ e, (B (move a e y)).im = 0 := by
    rw [← Complex.im_sum,h a y hy,Complex.zero_im]
  exact Complex.ext
    (zero (A := fun y => (B y).re) hn (fun y hy => by simp [hb y hy]) he x)
    (zero (A := fun y => (B y).im) hn (fun y hy => by simp [hb y hy]) hi x)

end Coherent.Pairs

end QGCT.Masking
