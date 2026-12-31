module

public import QGCT.Circle.Estimate
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform height on the unit circle from a discriminant bound
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Filter Topology

theorem poly {b : ℝ} (hb : 1 < b) (d : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^d ≤ b^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d hb).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← mul_div_assoc,div_lt_one (pow_pos (zero_lt_one.trans hb) n)] at hn
  exact hn.le

theorem sublinear {b : ℝ} (hb : 1 < b) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, (2*(n : ℝ))^D ≤ b^(2*n.sqrt) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (poly (one_lt_pow₀ hb (by decide : 2 ≠ (0:ℕ)))
    (2*D) (8^D))
  filter_upwards [eventually_ge_atTop (N*N),eventually_gt_atTop 0] with n hn h0
  have hs := Nat.sqrt_pos.mpr h0
  have ht := Nat.lt_succ_sqrt n
  have hh : 2 * n ≤ 8 * n.sqrt ^ 2 := by
    simp only [Nat.succ_eq_add_one] at ht
    nlinarith
  calc
    _ ≤ (8 * (n.sqrt : ℝ)^2)^D := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hh) _
    _ = 8^D * (n.sqrt : ℝ)^(2*D) := by rw [mul_pow,pow_mul]
    _ ≤ (b^2)^n.sqrt := hN _ (Nat.le_sqrt.mpr hn)
    _ = _ := (pow_mul _ _ _).symm

def Spread {n : ℕ} (d : ℕ) (z : Fin n → ℂ) :=
  1 ≤ delta z * (2 * (n : ℝ)) ^ (d*n)

theorem height {b : ℝ} (hb : 1 < b) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → Spread d z →
      ∀ u : ℂ, ‖u‖ = 1 → mass z u ≤ b^n := by
  filter_upwards [sublinear hb (8+d),eventually_gt_atTop 0] with n hs hn
  intro z hz hd u hu
  have hk := Nat.sqrt_pos.mpr hn
  have h0 : 0 < b := by linarith
  apply (pow_le_pow_iff_left₀ (mass_nonneg _ _) (pow_nonneg h0.le _)
    (by omega : 2*n.sqrt ≠ 0)).mp
  refine (estimate hn (Nat.sqrt_le n) hu hz hd).trans ?_
  rw [pow_mul,← pow_mul b,mul_comm n,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hs _

end QGCT.Circle
