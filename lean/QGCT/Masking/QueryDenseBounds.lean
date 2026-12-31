module

public import QGCT.Masking.QueryDenseGap

/-!
# Uniform powered-moment bounds for an arbitrary exponential edit radius

Both the small- and large-radius regimes are covered. With R = λⁿ,
a change of a (c+1)-st power costs at most a polynomial times
λⁿ max(λ,√2)^(cn) in raw units.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Dense

open Oscillation (Good)

variable {n c d m : ℕ} {f g : BooleanFunction n} {a : ℝ}

def base (a : ℝ) := max (Real.sqrt 2) a

def rate (a : ℝ) (c : ℕ) := a*(base a)^c

theorem base_pos (a : ℝ) : 0 < base a := lt_of_lt_of_le (by positivity) (le_max_left ..)

theorem amplitude_bound (ha : 0 ≤ a) (n d : ℕ) :
    amplitude n d (a^n) ≤ ((Oscillation.mass n d:ℝ)+2*d)*(base a)^n := by
  have hh : Oscillation.scale n 1 ≤ (base a)^n := by
    rw [Oscillation.scale,one_mul]
    exact pow_le_pow_left₀ (by positivity) (le_max_left ..) _
  have hu : a^n ≤ (base a)^n := pow_le_pow_left₀ ha (le_max_right ..) _
  rw [amplitude,add_mul,mul_comm (Oscillation.scale n 1)]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_le_mul_of_nonneg_left hu (by positivity))

theorem correlations (hg : Oscillation.Good d g) (ha : 0 ≤ a)
    (he : (edits f g:ℝ) ≤ a^n) (hm : m ≤ d) (xs : Fin m → BitString n) :
    moment f xs = moment g xs ∨
      |moment f xs| ≤ amplitude n d (a^n) ∧ |moment g xs| ≤ amplitude n d (a^n) ∧
      |moment f xs - moment g xs| ≤ 2*(d:ℝ)*a^n := by
  obtain ⟨S,hs⟩ := Recovery.through_distinct (n := n) (ℓ := d) ⟨⟨m,Nat.lt_succ_of_le hm⟩,xs⟩
  have hx (u : BooleanFunction n) : moment u xs = Oscillation.total S.val u :=
    (hs u).trans (Oscillation.total_eq S.val u).symm
  rw [hx,hx]
  rcases S.val.eq_empty_or_nonempty with h|h
  · left
    simp only [h,Oscillation.total,Oscillation.parity,prod_empty]
  have hr : |Oscillation.total S.val f - Oscillation.total S.val g| ≤ 2*(d:ℝ)*a^n := by
    apply (Oscillation.edits _ _ _).trans
    have := S.property
    gcongr
  have ht := hg.small h S.property
  have hp : |Oscillation.total S.val g| ≤ amplitude n d (a^n) := ht.trans (le_add_of_nonneg_right
    (by positivity))
  have hh : |Oscillation.total S.val f| ≤ amplitude n d (a^n) := by
    have hu := (abs_sub_abs_le_abs_sub ..).trans hr
    unfold amplitude
    linarith only [ht,hu]
  exact .inr ⟨hh,hp,hr⟩

theorem moment_bound (hg : Good d g) (ha : 0 ≤ a)
    (he : (edits f g:ℝ) ≤ a^n) (hm : m ≤ d) (c : ℕ) :
    Cycles.Close f g (c+1) m (Oscillation.weight n d c * (rate a c)^n) := by
  intro xs
  have hb := base_pos a
  rcases correlations hg ha he hm xs with h|⟨hh,hp,hr⟩
  · rw [h,sub_self,abs_zero]
    unfold rate
    positivity
  have hl := amplitude_bound ha n d
  apply (Oscillation.power_difference (hh.trans hl) (hp.trans hl) c).trans
  apply (mul_le_mul_of_nonneg_left hr (by positivity :
    0 ≤ (c+1:ℝ)*(((Oscillation.mass n d:ℝ)+2*d)*(base a)^n)^c)).trans
  rw [Oscillation.weight,rate,mul_pow,mul_pow,← pow_mul,mul_comm n c,pow_mul]
  push_cast
  exact le_of_eq (by ring)

end Coherent.Dense

end QGCT.Masking
