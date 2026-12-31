module

public import QGCT.Masking.QueryCycleFactorialScale

/-!
# Critical error at squared logarithmic resolution

The factorial gain permits a linear number of extra pairs in the
resolution parameter, rather than in the input width. Thus order
Ω((n/log n)²) suffices at every positive cycle count, including the
critical even case.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Cycles

variable {c : ℕ} {b w : ℝ} {r : ℕ → ℕ} {U : ℕ → Set ℕ} {x y : Tables}

theorem square_twice (hc : 0 < c) (hw : w^2 ≤ (2:ℝ)^(c-1)) (hr : Scale r)
    (hp : PolynomiallyBounded r)
    (h : ∀ᶠ n in atTop, Close (x n) (y n) c (2*(r n)^2) (2*w^n)) : Noise.Comparable x y := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  rcases Nat.eq_zero_or_pos c with rfl|hc
  · apply odd_twice (c := 1) (w := w) (by decide) hw hr
    exact h.mono fun n hn => hn.lower (Nat.le_self_pow (by decide) _)
  obtain ⟨s,hs,hh⟩ := enough_factorials hr hp hc
  obtain ⟨d,hd⟩ := hr.resolves_even
  apply robust (R := fun _ => 2) (C := fun n => 2*(c*(s*r n))) (K := fun n => r n ^ 2)
    (A := fun n => (n^d)^(2*c*s)) (e := fun n => (w^n/2)^(2*(s*r n))) (by fun_prop) (by fun_prop)
  filter_upwards [hd,h,hh,eventually_ge_atTop 2] with n hn he hl hpos
  obtain ⟨l,h₁,h₂,h₃⟩ := hl
  have ht := hn.pos
  refine ⟨he.raise_four hpos _,by decide,signal_factorial (Nat.mul_pos hs ht) hw h₁ h₂ h₃,
    by positivity,by positivity,?_⟩
  have hu := room hn (c := 2*(c*(s*r n))) (by positivity)
  rw [← pow_mul] at hu ⊢
  exact hu.trans_eq (congrArg ((n^d)^·) (by ring))

theorem square_scale (hc : 0 < c) (hw : w^2 ≤ (2:ℝ)^(c-1)) (hr : Scale r)
    (hp : PolynomiallyBounded r)
    (h : ∀ᶠ n in atTop, Close (x n) (y n) c (2*(r n)^2) (w^n)) : Noise.Comparable x y :=
  square_twice hc hw hr hp (h.mono fun _ hn => hn.double)

def Square (U : ℕ → Set ℕ) := ∃ r : ℕ → ℕ, Scale r ∧
  ∀ᶠ n in atTop, ∃ t ≥ r n ^ 2, 2*t ∈ U n

theorem square (hc : 0 < c) (hb : 0 < b) (he : 2^(c+1) ≤ b^2) (hu : Square U) :
    Both (Normalized U c b) := by
  rw [normalized_eq,both_iff]
  obtain ⟨r,hr,hh⟩ := hu
  let R := fun n => min n (r n)
  have hR : Scale R := Magnitude.scaled hr (Eventually.of_forall fun _ => le_rfl)
  have hp : PolynomiallyBounded R :=
    (show PolynomiallyBounded (fun n : ℕ => n) by fun_prop).mono_of_le fun _ => min_le_left _ _
  intro x y h
  apply square_scale hc ((le_iff hc hb).mpr he) hR hp
  filter_upwards [hh,h] with n hn he
  obtain ⟨t,ht,hm⟩ := hn
  exact (he _ hm).lower ((Nat.pow_le_pow_left (min_le_right n (r n)) _).trans ht)

end Coherent.Cycles

end QGCT.Masking
