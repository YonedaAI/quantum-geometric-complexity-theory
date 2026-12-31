module

public import QGCT.TensorPricing.Six

/-!
# Exact weighted costs through level six

Lengths a ≥ b ≥ c ≥ 0 are assigned to the three bonds. At levels 2
through 5 the cheapest path always wins. At level 6 the only other
candidate needed is the all-three restriction. We use natural logarithms
throughout this file. Division by log 2 converts all costs to bits.
-/

@[expose] public section
noncomputable section
open Real (log)

namespace QGCT.TensorPricing.Triangle

variable {K : Type*} [Field K] {p s q r : ℕ} {a b c : ℝ}

def weighted (a b c : ℝ) (p s q : ℕ) := a * log p + b * log s + c * log q

def costs (K : Type*) [Field K] (a b c : ℝ) (r : ℕ) : Set ℝ :=
  {u | ∃ p s q, Supports K p s q r ∧ weighted a b c p s q = u}

theorem path_mem (K : Type*) [Field K] (a b c : ℝ) (r : ℕ) :
    (b+c) * log r ∈ costs K a b c r :=
  ⟨1,r,r,(supports_path K r).swapPS, by simp [weighted,add_mul]⟩

theorem Supports.weighted_path (h : Supports K p s q r)
    (hr : 0 < r) (hv : r^2 ≤ p*s*q) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    (b+c)*log r ≤ weighted a b c p s q := by
  obtain ⟨hp,hs,_⟩ := h.positive hr
  have h₁ : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp)
  have h₂ := Real.log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le (α := ℝ) |>.mpr h.cut)
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h₂
  have h₃ := h.cost_ge_of_volume_ge hr hv
  unfold unitCost at h₃
  unfold weighted
  linarith only [mul_nonneg (sub_nonneg.mpr hab) h₁,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hbc), mul_le_mul_of_nonneg_left h₃ hc]

theorem least_small (K : Type*) [Field K] (hr : 2 ≤ r) (hr' : r ≤ 5)
    (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    IsLeast (costs K a b c r) ((b+c)*log r) := by
  refine ⟨path_mem K a b c r,?_⟩
  rintro _ ⟨p,s,q,h,rfl⟩
  exact h.weighted_path (by omega) (h.volume_ge_small hr hr') hab hbc hc

theorem weighted_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : x ≤ p) (hs : y ≤ s) (hq : z ≤ q) :
    weighted a b c x y z ≤ weighted a b c p s q :=
  add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hp)) ha)
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hs)) hb))
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hq)) hc)

/-- The possible (2,4,4) profile lies above a convex combination
of the path and the symmetric triangle for all nonnegative lengths. -/
theorem min_le_two_four (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min ((b+c)*log 6) ((a+b+c)*log 3) ≤ weighted a b c 2 4 4 := by
  have hu : 3*log 3 ≤ 5*log 2 := by
    have h := Real.log_le_log (by norm_num : 0 < (3:ℝ)^3) (by norm_num : (3:ℝ)^3 ≤ 2^5)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hv : 2*log 6 + 3*log 3 ≤ 5*log 4 := by
    have h := Real.log_le_log (by norm_num : 0 < (6:ℝ)^2*3^3)
      (by norm_num : (6:ℝ)^2*3^3 ≤ 4^5)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  unfold weighted
  push_cast
  linarith only [min_le_left ((b+c)*log 6) ((a+b+c)*log 3),
    min_le_right ((b+c)*log 6) ((a+b+c)*log 3),mul_le_mul_of_nonneg_left hu ha,
    mul_le_mul_of_nonneg_left hv (add_nonneg hb hc)]

theorem Supports.weighted_six (h : Supports K p s q 6)
    (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    min ((b+c)*log 6) ((a+b+c)*log 3) ≤ weighted a b c p s q := by
  have hb := hc.trans hbc
  have ha := hb.trans hab
  rcases lt_or_ge (p*s*q) (6^2) with hv|hv
  case inr =>
    apply (min_le_left _ _).trans
    simpa only [Nat.cast_ofNat] using h.weighted_path (by decide) hv hab hbc hc
  obtain ⟨hp,hs,hq⟩ := h.edge_lower hv
  obtain ⟨hps,hpq,hsq⟩ := h.all_gaps hv
  have hmin := min_le_two_four ha hb hc
  have hh := sub_nonneg.mpr (Real.log_le_log (by norm_num : 0 < (2:ℝ)) (by norm_num : (2:ℝ) ≤ 4))
  rcases hp.eq_or_lt with he|hp
  · subst p
    exact hmin.trans (weighted_mono ha hb hc (by decide) (by decide) (by decide)
      le_rfl (by omega) (by omega))
  rcases hs.eq_or_lt with he|hs
  · subst s
    apply hmin.trans
    apply le_trans _ (weighted_mono ha hb hc (x := 4) (y := 2) (z := 4)
      (by decide) (by decide) (by decide) (by omega) le_rfl (by omega))
    unfold weighted
    push_cast
    linarith only [mul_nonneg (sub_nonneg.mpr hab) hh]
  rcases hq.eq_or_lt with he|hq
  · subst q
    apply hmin.trans
    apply le_trans _ (weighted_mono ha hb hc (x := 4) (y := 4) (z := 2)
      (by decide) (by decide) (by decide) (by omega) (by omega) le_rfl)
    unfold weighted
    push_cast
    linarith only [mul_nonneg (sub_nonneg.mpr (hbc.trans hab)) hh]
  apply (min_le_right _ _).trans
  simpa only [weighted, Nat.cast_ofNat, add_mul] using
    weighted_mono ha hb hc (x := 3) (y := 3) (z := 3)
      (by decide) (by decide) (by decide) hp hs hq

theorem least_six (K : Type*) [Field K] (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    IsLeast (costs K a b c 6) (min ((b+c)*log 6) ((a+b+c)*log 3)) := by
  refine ⟨?_,?_⟩
  · rcases le_total ((b+c)*log 6) ((a+b+c)*log 3) with h|h
    · rw [min_eq_left h]
      simpa only [Nat.cast_ofNat] using path_mem K a b c 6
    rw [min_eq_right h]
    exact ⟨3,3,3,supports_six K,by simp [weighted, add_mul]⟩
  rintro _ ⟨p,s,q,h,rfl⟩
  exact h.weighted_six hab hbc hc

theorem six_beats_path_iff (a b c : ℝ) :
    (a+b+c)*log 3 < (b+c)*log 6 ↔ a*log 3 < (b+c)*log 2 := by
  have h : log 6 = log 2 + log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h]
  constructor <;> intro hh <;> linarith only [hh]

end QGCT.TensorPricing.Triangle
