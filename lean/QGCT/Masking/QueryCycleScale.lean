module

public import QGCT.Masking.QueryCycleGrowth
public import QGCT.Masking.QueryCycleSpacing
public import QGCT.Masking.NoiseScale

/-!
# Two preservation results at logarithmic order loss

A raw tolerance wⁿ preserves polynomial resources at the usual order
whenever w² < 2^(c−1). Equality is included for all odd positive c.
At the endpoint the general result has an extra factor n in the order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Rigidity Filter
open scoped Classical

namespace Coherent.Cycles

variable {n c t k B : ℕ} {w δ : ℝ} {f g : BooleanFunction n}
  {x y : Tables} {K : ℕ → ℕ}

theorem Close.lower (h : Close f g c (2*k) δ) (ht : t ≤ k) :
    Close f g c (2*t) δ := by
  intro xs
  have he (d : ℕ) (hd : d = 2*k) (ys : Fin d → BitString n) :
      |(zmoment f ys:ℝ)^c - (zmoment g ys:ℝ)^c| ≤ δ := by
    subst d
    rw [zmoment_cast,zmoment_cast]
    exact h ys
  rw [← zmoment_cast,← zmoment_cast,← zmoment_extend f xs (k-t),← zmoment_extend g xs (k-t)]
  exact he _ (by omega) _

theorem Close.unit (h : Close f g 1 k δ) (hd : δ ≤ 1) : Magnitude.Same f g k := by
  intro xs
  have hi (u v : BooleanFunction n) (he : Close u v 1 k δ) :
      |moment u xs| ≤ |moment v xs| := by
    by_contra! hx
    have hh := (abs_sub_abs_le_abs_sub (moment u xs) (moment v xs))
    have h₁ := he xs
    simp only [pow_one] at h₁
    linarith only [hd,hh,h₁,moment_gap xs hx]
  exact le_antisymm (hi f g h) (hi g f h.symm)

theorem Close.double (h : Close f g c k δ) : Close f g c k (2*δ) := by
  intro xs
  linarith only [h xs,abs_nonneg (moment f xs ^ c - moment g xs ^ c)]

theorem odd_twice (ho : Odd c) (hw : w^2 ≤ (2:ℝ)^(c-1)) (hK : Scale K)
    (h : ∀ᶠ n in atTop, Close (x n) (y n) c (2*K n) (2*w^n)) : Noise.Comparable x y := by
  obtain ⟨l,rfl⟩ := ho
  cases l with
  | zero =>
    norm_num at hw
    apply Magnitude.transfer hK
    filter_upwards [h,eventually_ge_atTop 2] with n hn hp
    apply hn.unit_four hp
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hw
  | succ l =>
    rw [Nat.mul_succ,show 2*l+2+1 = 3+2*l by omega] at h
    apply transfer (r := 1) (c := 3+2*l) (e := fun n => 2*w^n) (by omega) (by decide) hK
    filter_upwards [h,eventually_ge_atTop 2] with n hn hp
    refine ⟨hn,signal_two hp ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (le_abs_self _).trans
    rw [abs_pow,← pow_mul,mul_comm,pow_mul]
    apply pow_le_pow_left₀ (abs_nonneg _)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,← pow_mul,mul_comm]
    exact hw

theorem odd_scale (ho : Odd c) (hw : w^2 ≤ (2:ℝ)^(c-1)) (hK : Scale K)
    (h : ∀ᶠ n in atTop, Close (x n) (y n) c (2*K n) (w^n)) : Noise.Comparable x y :=
  odd_twice ho hw hK (h.mono fun _ hn => hn.double)

theorem strict_twice (hc : 0 < c) (hw : w^2 < (2:ℝ)^(c-1)) (hK : Scale K)
    (h : ∀ᶠ n in atTop, Close (x n) (y n) c (2*K n) (2*w^n)) : Noise.Comparable x y := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rcases Nat.eq_zero_or_pos c with rfl|hp
  · exact odd_twice (by decide) hw.le hK h
  obtain ⟨t,ht,ha⟩ := Room.exists (c := c) hw
  apply transfer (r := 2) (c := 2*(c*t)) (e := fun n => (w^n/2)^(2*t)) (by positivity)
    (by decide) hK
  filter_upwards [h,eventually_ge_atTop 2] with n hn hl
  exact ⟨hn.raise_four hl _,(ha n).signal hp ht⟩

theorem strict_scale (hc : 0 < c) (hw : w^2 < (2:ℝ)^(c-1)) (hK : Scale K)
    (h : ∀ᶠ n in atTop, Close (x n) (y n) c (2*K n) (w^n)) : Noise.Comparable x y :=
  strict_twice hc hw hK (h.mono fun _ hn => hn.double)

theorem endpoint_scale (hc : 0 < c) (hw : w^2 ≤ (2:ℝ)^(c-1)) (hK : Scale K)
    (h : ∀ᶠ n in atTop, Close (x n) (y n) c (2*((n+1)*K n)) (w^n)) : Noise.Comparable x y := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rcases Nat.eq_zero_or_pos c with rfl|hp
  · apply odd_scale (c := 1) (w := w) (by decide) hw hK
    exact h.mono fun n hn => hn.lower (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨d,hd⟩ := hK.resolves_even
  apply robust (R := fun _ => 2) (C := fun n => 2*(c*(n+1))) (K := fun n => (n+1)*K n)
    (A := fun n => (n^d)^(2*c)) (e := fun n => (w^n/2)^(2*(n+1))) (by fun_prop) (by fun_prop)
  filter_upwards [hd,h,eventually_ge_atTop 1] with n hn he hpos
  refine ⟨he.raise _,by decide,(Room.critical (by omega) hw).signal hp (by omega),
    Nat.mul_pos (Nat.succ_pos _) hn.pos,by positivity,?_⟩
  have hh := room hn (c := 2*(c*(n+1))) (by positivity)
  rwa [← mul_assoc 2 c (n+1),pow_mul (n^d) (2*c),← pow_mul _ (n+1),mul_left_comm (n+1) 2,
    mul_assoc 2 c (n+1)] at hh

end Coherent.Cycles

end QGCT.Masking
