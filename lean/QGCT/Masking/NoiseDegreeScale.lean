module

public import QGCT.Masking.NoiseOrderLower

/-!
# The two necessary conditions for fixed-degree references

The half order must eventually reach 2^r for degree at most r+1.
The unnormalized tolerance must be bounded by a polynomial times
the half order. Polynomially bounded orders force any successful
tolerance to be small, so no upper restriction is then needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Noise

variable {r : ℕ} {T : ℕ → ℕ} {e e' : ℕ → ℝ}
  {P : (n : ℕ) → BooleanFunction n → BooleanFunction n → Prop}

def Precision (T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in atTop, e n * 2^n ≤ (T n:ℝ) * p n

def DegreeScale (r : ℕ) (T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 2^r ≤ T n) ∧ Precision T e

theorem Precision.small (h : Precision T e) (ht : PolynomiallyBounded T) :
    ∀ᶠ n in atTop, e n < 1/8 := by
  obtain ⟨p,hp,hh⟩ := h
  have hc : PolynomiallyBounded (fun n => 8 * (T n * p n)) := by fun_prop
  obtain ⟨j,hj⟩ := hc
  filter_upwards [hh,hj,power_domination j] with n hn h₁ h₂
  have hu : 8 * ((T n : ℝ) * p n) < 2^n := by exact_mod_cast h₁.trans_lt h₂
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 2^n)
  linarith

theorem Precision.admissible (h : Precision T e) (ht : PolynomiallyBounded T)
    (he : ∀ᶠ n in atTop, 0 ≤ e n) : Admissible e := by
  filter_upwards [he,h.small ht] with _ hn hu
  exact ⟨hn,hu.le⟩

theorem Measures.precision_minor (hp : Measures P T e) (h : DegreePrice r P)
    (he : Admissible e') (hm : ∀ᶠ n in atTop, e' n ≤ e n) : Precision T e' := by
  obtain ⟨F,hf,hs⟩ := ball_test emptyTable (fun n => 2*T n) he
  have hh : SparseScale (fun n => 2*T n) e' := by
    apply hs
    apply h F emptyTable
    filter_upwards [hp,hf,hp.order h,he,hm] with n hn hF ht hε hl
    have ht' := lt_of_lt_of_le (by positivity : 0 < 2^r) ht
    refine ⟨Low.empty _,(hn _ _).2.1 ht' (fun S hS => ?_)⟩
    exact (radius_tv hε.1 hF.1 S hS).trans (by linarith)
  obtain ⟨p,hp,hh⟩ := (sparseScale_iff he).mp hh
  refine ⟨fun n => 2 * p n,by fun_prop,?_⟩
  filter_upwards [hh] with n hn
  exact hn.2.trans (by push_cast;exact le_of_eq (by ring))

theorem Measures.necessary_scale (hp : Measures P T e) (he : Admissible e)
    (h : DegreePrice r P) : DegreeScale r T e :=
  ⟨hp.order h,hp.precision_minor h he (Eventually.of_forall fun _ => le_rfl)⟩

theorem Measures.necessary_poly (hp : Measures P T e) (ht : PolynomiallyBounded T)
    (he : ∀ᶠ n in atTop, 0 ≤ e n) (h : DegreePrice r P) : DegreeScale r T e := by
  let a (n : ℕ) := min (e n) (1/8)
  have ha : Admissible a := he.mono fun _ h₀ => ⟨le_min h₀ (by norm_num),min_le_right _ _⟩
  have hh := (hp.precision_minor h ha (Eventually.of_forall fun _ => min_le_left _ _)).small ht
  apply hp.necessary_scale _ h
  filter_upwards [he,hh] with n hn hl
  exact ⟨hn,le_of_not_gt (fun hx => hl.not_ge (le_min hx.le le_rfl))⟩

end Noise

end QGCT.Masking
