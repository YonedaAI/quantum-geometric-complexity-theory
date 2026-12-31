module

public import QGCT.Masking.QuerySignalScale

/-!
# The exact certificate cutoff persists under exponentially growing auxiliary tests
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

def comparisons (v b : ℝ) : Magnitude.Tests := fun n f g => Tested (v^n) (1/b^n) f g

theorem comparison_tolerance (hb : 0<b) (hv : 0<v) :
    EditTolerance (v*b) (comparisons v b) := by
  intro a ha
  refine Eventually.of_forall fun n f g he => tested_of_edits ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (v^n),mul_assoc,
    ← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha.le n)
    (by positivity)).trans he

theorem compared_entries (hv : 1<v) (b : ℝ) :
    Stronger (comparisons v b) (Mixed.Reads (window id 1 True) b) := by
  filter_upwards [Dense.growth (show PolynomiallyBounded (fun n => 2*n) by fun_prop)
    zero_lt_one hv] with n hn
  intro f g h
  rintro d _ ⟨hd,_,rfl⟩
  apply h.entry
  change d ≤ n at hd
  push_cast at hn
  rw [one_pow,mul_one] at hn
  rw [Nat.cast_one,mul_one]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by norm_num : (0:ℝ)≤2)).trans hn

theorem quotient_entries (hα : 0<α) (hl : α≤1) (hb : (2:ℝ)^α ≤ b) :
    Conditional α (Magnitude.interval id (fun _ => True)) (Mixed.Reads (window id 1 True) b) := by
  have hp := (Real.one_le_rpow (by norm_num) hα.le).trans hb
  have hw : Mixed.high_capped (window id 1 True) (adjust α b) :=
    ⟨id,by fun_prop,Eventually.of_forall fun _ _ _ hu _ _ => hu.1⟩
  have hh := Conditional.entries hα hl hp hw
  have he : Mixed.admitted (window id 1 True) (adjust α b) =
      Magnitude.interval id (fun _ => True) := by
    ext n d
    constructor
    · rintro ⟨_,⟨hd,_,_⟩,_⟩
      exact ⟨hd,trivial⟩
    intro hx
    exact ⟨1,⟨hx.1,trivial,rfl⟩,by decide,
      (admitted_iff hα (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hb 2)⟩
  rw [he] at hh
  exact hh

theorem base_covers (hA : Base A) : Coverage A id := by
  refine ⟨1,?_⟩
  filter_upwards [hA,eventually_ge_atTop 2] with n hn hu
  have hp : 0 < Nat.log 2 (A n) := Nat.log_pos (by decide) (hu.trans hn)
  exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem comparisons_criterion (hr : HiddenRange α r (v*b)) (hα : 0<α) (hl : α≤1)
    (ha : 2≤a) (hb : (2:ℝ)^α ≤ b) (hv : 1<v)
    (hA : Base A) (hf : BelowFull A) (hc : 0<c) (k : ℕ) (P : Prop) :
    let C := Mixed.Reads (window (fun _ => k) c P) a
    let M := pair C (comparisons v b)
    DepthClassification α A r M (P ∧ 2^(r+1)≤k) ∧
      (¬ (P ∧ 2^(r+1)≤k) → Everywhere α r M) := by
  have hp : 0<b := lt_of_lt_of_le (by positivity) hb
  have hh := comparison_tolerance hp (zero_lt_one.trans hv)
  exact ⟨hr.enlarge hα hl ha (by positivity) hA hf (quotient_entries hα hl hb)
      ((interval_coverage hA).mpr (base_covers hA)) (compared_entries hv b) hh hc k P,
    hr.blind (by linarith) (by positivity) hh hc⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
