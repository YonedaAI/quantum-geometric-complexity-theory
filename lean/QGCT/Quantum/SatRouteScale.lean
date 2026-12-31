module

public import QGCT.Quantum.SatRouteNetwork

/-!
# Every sufficiently large length preserves the logarithmic exponent
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness
open Cslib.Circuits.Frontier Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped Classical

namespace QGCT.Quantum.SatRoute

variable {h n b L : ℕ} {I : Type}

lemma need_mono : Monotone need := by
  intro i j hij
  unfold need width
  exact Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hij) (by omega)) _

lemma need_next (hh : 8 ≤ h) : need (h+1) ≤ 128*(2^h*h) := by
  have h₁ : 256 ≤ 2^h := Nat.pow_le_pow_right (n:=2) (by decide) hh
  have h₂ := Nat.mul_le_mul_left (2^h) hh
  unfold need width
  rw [pow_succ]
  nlinarith only [h₁,h₂]

/-- Select a comparable dyadic record count even between adjacent
special lengths. The cutoff on h can be prescribed independently. -/
lemma scale (t : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∃ h, t ≤ h ∧ 8 ≤ h ∧ need h ≤ L ∧ L ≤ 128*(2^h*h) := by
  filter_upwards [eventually_ge_atTop (need (max t 8))] with L hL
  have he : ∃ h, L < need h := by
    refine ⟨L,lt_of_lt_of_le Nat.lt_two_pow_self ?_⟩
    unfold need width
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)
  let j := Nat.find he
  have hj : L < need j := Nat.find_spec he
  have hm : max t 8 < j := by
    by_contra! hh
    exact hj.not_ge ((need_mono hh).trans hL)
  let h := j-1
  have hh : 8 ≤ h := by unfold h;omega
  have hu : need h ≤ L := le_of_not_gt (Nat.find_min he (show h < j by unfold h;omega))
  rw [show j = h+1 by unfold h;omega] at hj
  exact ⟨h,by unfold h;omega,hh,hu,hj.le.trans (need_next hh)⟩

lemma scale_log (hh : 8 ≤ h) (hp : 0 < L) (hl : L ≤ 128*(2^h*h)) :
    Real.logb 2 L ≤ 3*h := by
  have h₁ : 128 ≤ 2^h := le_trans (by decide : 128 ≤ 2^8)
    (Nat.pow_le_pow_right (by decide) hh)
  have h₂ : L ≤ 2^(h+(h+h)) := by
    rw [pow_add,pow_add]
    exact hl.trans (Nat.mul_le_mul h₁ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
  have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast hp : (0:ℝ) < L)
    (show (L:ℝ) ≤ 2^(h+(h+h)) by exact_mod_cast h₂)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at ht
  push_cast at ht
  linarith

def coefficient (a : ℝ) := 1 / (2048 * (3:ℝ)^a)

lemma coefficient_pos (a : ℝ) : 0 < coefficient a := by unfold coefficient;positivity

lemma compare {a : ℝ} (ha : 0 < a) (hh : 8 ≤ h) (hp : 0 < L)
    (hl : L ≤ 128*(2^h*h)) :
    16 * (coefficient a * L * (Real.logb 2 L) ^ a) ≤
      (2^h*h : ℕ) * (h : ℝ)^a := by
  have hlog := Real.rpow_le_rpow
    (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hp : (1:ℝ) ≤ L))
    (scale_log hh hp hl) ha.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hlog
  have hL : (L:ℝ) ≤ 128 * (2^h*h : ℕ) := by exact_mod_cast hl
  have hx := mul_le_mul hL hlog
    (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hp : (1:ℝ) ≤ L)) _)
    (by positivity)
  have h₃ : (0:ℝ) < 3^a := by positivity
  unfold coefficient
  field_simp
  linarith only [hx]

lemma conversion {a : ℝ} {s : ℕ} (ha : 0 < a) (hh : 8 ≤ h)
    (ht : 512 < (h:ℝ)^a) (hL : need h ≤ L) (hl : L ≤ 128*(2^h*h))
    (hs : (2^h*h : ℕ) * (h : ℝ)^a ≤ ((L + 3*2^h*h + 8*s + 5 : ℕ) : ℝ)) :
    coefficient a * L * (Real.logb 2 L)^a < s := by
  have hp : 0 < L := lt_of_lt_of_le (by unfold need;omega) hL
  have he := compare ha hh hp hl
  have hn : 0 < (2^h*h : ℕ) := by
    have : 0 < h := by omega
    positivity
  have hx := mul_lt_mul_of_pos_left ht (show (0:ℝ) < (2^h*h : ℕ) by exact_mod_cast hn)
  have hL' : (L:ℝ) ≤ 128 * (2^h*h : ℕ) := by exact_mod_cast hl
  have hm : (1:ℝ) ≤ (2^h*h : ℕ) := by exact_mod_cast hn
  push_cast at *
  linarith only [he,hx,hL',hm,hs]

end QGCT.Quantum.SatRoute
