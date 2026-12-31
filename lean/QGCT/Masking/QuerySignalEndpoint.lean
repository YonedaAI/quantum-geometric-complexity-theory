module

public import QGCT.Masking.QuerySignalChargeLaw

/-!
# The sharp exponential endpoint for all charged measurements
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

variable {V₀ : ℕ → ℝ}

theorem paid_exponential (hv : 1<v) (ha : Base A) (r : ℕ) :
    (∀ᶠ n in atTop, (thresholdFee r:ℝ) ≤ v^n) ∧ Coverage A (paidDepth (fun n => v^n) r) := by
  have hh : ∀ᶠ n : ℕ in atTop, (thresholdFee r:ℝ)*(n+1) ≤ v^n := by
    filter_upwards [Dense.growth (show PolynomiallyBounded (fun n =>
      thresholdFee r*(n+1)) by fun_prop) zero_lt_one hv] with n hn
    simpa using hn
  refine ⟨hh.mono (fun _ hn => (le_mul_of_one_le_right (by positivity) (by simp)).trans hn), (half_covers ha).mono (c:=1) ?_⟩
  filter_upwards [hh] with n hn
  have hp := thresholdFee_pos r
  have hu : n+1 ≤ ⌊v^n / thresholdFee r⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one,mul_comm]
    exact hn
  simp only [paidDepth,one_mul]
  omega

theorem exponential_precision (hα : 0<α) (hb : (2:ℝ)^α ≤ b) :
    ∀ᶠ n in atTop, 0≤1/b^n ∧ 1/b^n*2^width α n ≤ 1 := by
  have hp : 0<b := lt_of_lt_of_le (by positivity) hb
  refine Eventually.of_forall fun n => ⟨by positivity,?_⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  have hu := (rate_bounds hα 0 n).1
  simp only [rate,Nat.zero_add,pow_one] at hu
  exact hu.trans (pow_le_pow_left₀ (by positivity) hb n)

theorem small_raw (hv : 0<v) (hb : 0<b) (hh : 2≤v*b) (n : ℕ) :
    rawError (fun n => v^n) (fun n => 1/b^n) n ≤ 1 := by
  change ⌊1/b^n*2^n/v^n⌋₊ ≤ 1
  apply Nat.floor_le_of_le
  rw [Nat.cast_one,div_le_iff₀ (by positivity),one_mul,one_div,inv_mul_le_iff₀ (by positivity),
    mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) hh _

theorem comparison_law (h : CloudAt α r) (hα : 0<α) (hl : α<1) (ha : Base A)
    (hw : EvenCap W) (he : NonnegOn W E₀) (hv : 1<v) (hb : (2:ℝ)^α ≤ b) :
    DepthClassification α A r (pair (ReadsAt W E₀) (comparisons v b))
      (2 ≤ v*b ∨ Fits A (allowance W E₀ r)) := by
  have hp : 0<b := lt_of_lt_of_le (by positivity) hb
  rcases lt_or_ge (v*b) 2 with hh|hh
  · exact (h.classify (comparison_sight hα hv hb _) hα hl ha (half_covers ha)
      (comparison_tolerance hp (zero_lt_one.trans hv)) (by positivity) hh hw he).iff
      (or_iff_right hh.not_ge).symm
  obtain ⟨ht,hc⟩ := paid_exponential hv ha r
  apply (metered_law h hα hl ha hw he ht (exponential_precision hα hb) hc).iff
  refine ⟨fun _ => .inl hh,fun _ => ?_⟩
  apply (ha.poly (show PolynomiallyBounded (fun _ => 1) by fun_prop)).weaken
  exact Eventually.of_forall fun n => (min_le_right ..).trans (small_raw (zero_lt_one.trans hv) hp hh n)

theorem shallow_law (hα : 0<α) (hl : α<1) (hr : r≤1) (ha : Base A) (hw : EvenCap W)
    (he : NonnegOn W E₀) (hv : 1<v) (hb : (2:ℝ)^α ≤ b) :
    DepthClassification α A r (pair (ReadsAt W E₀) (comparisons v b))
      (2 ≤ v*b ∨ Fits A (allowance W E₀ r)) := by
  apply comparison_law _ hα hl ha hw he hv hb
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · exact dense_cloud_zero hα hl
  exact dense_cloud_one hα hl

end Coherent.Quotients.Fusion

end QGCT.Masking
