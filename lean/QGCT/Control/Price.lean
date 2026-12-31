module

public import QGCT.Control.Spacing

/-!
# A constant-factor formula for the price of the first witness
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

open QGCT.Spectral QGCT.Comparison Real

variable {s : Bool} {i j d k : ℕ}

theorem First.stop (h : First s i d j) {a : ℕ} (ha : a < 2*j+3) :
    multiplier d (frequency (stream s i a)) ≤ base d := by
  rcases (no_higher h.silent ha).eq_or_lt with he|he
  · rw [he]; exact le_rfl
  rw [vanishes he]
  exact (base_pos _).le

theorem First.response (h : First s i d j) :
    2*reading s i d ≤ (1/2:ℝ)^j * base d + (1/2:ℝ)^(2*j+3) := by
  have ht := (Torsion.error s i (2*j+3) d).2
  rw [cast_amplitude] at ht
  let f := fun a => mass a * multiplier d (frequency (stream s i a))
  have he : ∑ a ∈ range j, f a = 0 :=
    sum_eq_zero fun a ha => by unfold f; rw [vanishes (h.silent a (mem_range.mp ha)),mul_zero]
  have hh : ∑ a ∈ range (2*j+3), f a ≤ (1/2:ℝ)^j * base d := by
    rw [show 2*j+3 = j+(j+3) by omega,sum_range_add,he,zero_add]
    simp only [add_comm j]
    have hv : HasSum (fun a => mass (a+j) * base d) ((1/2:ℝ)^j * base d) :=
      (Spectral.tail j).mul_right _
    refine (sum_le_sum fun a (ha : a ∈ range (3+j)) => ?_).trans
      (sum_le_hasSum _ (fun _ _ => mul_nonneg (mass_pos _).le (base_pos _).le) hv)
    exact mul_le_mul_of_nonneg_left (h.stop (by have := mem_range.mp ha; omega)) (mass_pos _).le
  unfold f at hh
  linarith

theorem First.bounds (h : First s i d j) :
    (1/2:ℝ)^j * base d / 4 ≤ reading s i d ∧
      reading s i d ≤ 9/16 * ((1/2:ℝ)^j * base d) := by
  constructor
  · have hh := Control.heard s i h.heard
    rw [mass,pow_succ] at hh
    linarith
  have hu := h.response
  rw [two_mul j,pow_add,pow_add] at hu
  have hh := mul_le_mul_of_nonneg_left h.gap (show 0 ≤ (1/2:ℝ)^j by positivity)
  linarith

theorem First.lower (h : First s i d j) (hk : Achieves (reading s i d) k) :
    (8:ℝ)/9 * 2^j ≤ k * base d := by
  have hu := read_interval s i d
  have hn := necessary hu.1 hu.2 hk
  have hh := mul_le_mul_of_nonneg_left h.bounds.2 (Nat.cast_nonneg k)
  rw [div_pow,one_pow,one_div,inv_mul_eq_div] at hh
  have hm : (1:ℝ) ≤ 9/8 * k * base d / 2^j := by
    rw [mul_div_assoc]
    linarith
  rw [le_div_iff₀ (by positivity)] at hm
  linarith

theorem First.upper (h : First s i d j) (hk : 2*π/3 * 2^j ≤ k * base d) :
    Achieves (reading s i d) k := by
  apply sufficient_cost s i h.heard
  rw [mass,pow_succ,div_pow,one_pow,one_div]
  field_simp
  linarith

end QGCT.Control
