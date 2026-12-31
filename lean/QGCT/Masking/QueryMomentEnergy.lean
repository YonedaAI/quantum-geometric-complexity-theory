module

public import QGCT.Masking.QueryMomentBound
public import QGCT.Masking.QueryMultiplier

/-!
# Parseval controls collisions in every eligible signed list

No injectivity of the address list is needed. The multiplier condition
bounds the energy of the empirical signed measure, including repeated
samples, and hence bounds all even moments against a uniform table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Rigidity

namespace Coherent.Binary

open Amplifier

variable {n m B : ℕ} {u : BooleanFunction n} {z : Fin m → BitString n}

def transform (v : BitString n → ℝ) (w : BitString n) : ℝ := ∑ x, v x * chi w x

theorem inverse (v : BitString n → ℝ) (x : BitString n) :
    ∑ w, transform v w * chi w x = 2^n * v x := by
  simp only [transform,sum_mul]
  rw [sum_comm]
  have he (y : BitString n) : ∑ w, v y * chi w y * chi w x =
      v y * (if y = x then (2:ℝ)^n else 0) := by
    have hh : ∑ w, (chi w y:ℝ) * chi w x = if y = x then (2:ℝ)^n else 0 := by
      simp only [fun w => chi_comm w x,fun w => chi_comm w y]
      exact_mod_cast orthogonality y x
    simp_rw [mul_assoc]
    rw [← mul_sum,hh]
  simp only [he,mul_ite,mul_zero]
  simp [mul_comm]

theorem parseval (v : BitString n → ℝ) :
    energy (transform v) = 2^n * energy v := by
  have he (w) : (transform v w)^2 = ∑ x, v x * (transform v w * chi w x) := by
    rw [sq,show transform v w = ∑ x, v x * chi w x from rfl]
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  simp only [energy,he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,inverse]
  ring

def mass (u : BooleanFunction n) (z : Fin m → BitString n) (x : BitString n) : ℝ :=
  ∑ i, if x = z i then sign (u (z i)) else 0

theorem integrate (u : BooleanFunction n) (z : Fin m → BitString n) (v : BitString n → ℝ) :
    ∑ x, mass u z x * v x = ∑ i, sign (u (z i)) * v (z i) := by
  simp only [mass,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem bounded_energy (hb : Bounded B u z) (hm : 0 < m) :
    (B:ℝ)^2 * energy (mass u z) ≤ (m:ℝ)^2 := by
  have he (w) : (B:ℝ)^2 * transform (mass u z) w ^ 2 ≤ (m:ℝ)^2 := by
    have hw := hb w
    rw [Amplifier.multiplier,div_mul_eq_mul_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<m),
      div_le_iff₀ (by positivity : (0:ℝ)<m),one_mul] at hw
    rw [← mul_pow,transform,integrate]
    exact sq_le_sq.mpr (hw.trans (le_abs_self _))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  rw [mul_left_comm,← parseval,energy,mul_sum]
  exact (sum_le_sum (s := univ) fun w _ => he w).trans (by simp)

theorem signed_correlation (u g : BooleanFunction n) (z : Fin m → BitString n)
    (a : BitString n) : signedSum (mass u z) (translates g a) = correlation u z g a :=
  integrate u z (fun x => sign (g (shift a x)))

theorem total_response (u : BooleanFunction n) (z : Fin m → BitString n) (t : ℕ) :
    ∑ g, Moments.response t u z g =
      2^n * ∑ g, signedSum (mass u z) g ^ (2*t) := by
  have ht (a : BitString n) : Function.Involutive (fun g : BooleanFunction n => translates g a) := by
    intro g
    funext x
    simp [translates,shift_twice]
  have hi (a : BitString n) : ∑ g, correlation u z g a ^ (2*t) =
      ∑ g, signedSum (mass u z) g ^ (2*t) := by
    exact Fintype.sum_equiv ((ht a).toPerm _) _ _ fun g =>
      congrArg (· ^ (2*t)) (signed_correlation u g z a).symm
  unfold Moments.response
  rw [sum_comm]
  simp [hi]

end Coherent.Binary

end QGCT.Masking
