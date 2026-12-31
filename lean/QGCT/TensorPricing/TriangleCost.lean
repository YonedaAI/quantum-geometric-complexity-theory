module

public import QGCT.TensorPricing.TrianglePencil
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Sharp and strict cost bounds for unit triangles

The cost is the sum of the three natural logarithms of the bond dimensions.
We first bound the integer product of those dimensions. A cost below the
path construction requires at least two dimensions of slack at every
vertex. This yields the exact minimum through level five and a strict
improvement on half the logarithmic perimeter at every level above one.
-/

@[expose] public section

set_option autoImplicit false

namespace QGCT.TensorPricing.Triangle

variable {K : Type*} [Field K] {p s q r : ℕ}

theorem supports_path (K : Type*) [Field K] (r : ℕ) : Supports K r 1 r r :=
  supports_of_le K (by simp) le_rfl

theorem Supports.positive (h : Supports K p s q r) (hr : 0 < r) :
    0 < p ∧ 0 < s ∧ 0 < q := by
  have hp := h.cut
  have hq := h.swapSQ.cut
  refine ⟨?_, ?_, ?_⟩
  · by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hp
    omega
  · by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hp
    omega
  · by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hq
    omega

theorem Supports.volume_ge_of_near_saturated (h : Supports K p s q r)
    (hsat : p * s ≤ r + 1) : r ^ 2 ≤ p * s * q := by
  rw [pow_two]
  exact Nat.mul_le_mul h.cut ((supports_near_saturated_iff K h.cut hsat).mp h)

/-- A sub-path cost requires at least two spare dimensions at the first terminal. -/
theorem Supports.pair_gap (h : Supports K p s q r) (hv : p * s * q < r ^ 2) :
    r + 2 ≤ p * s := by
  by_contra! hle
  exact hv.not_ge (h.volume_ge_of_near_saturated (by omega))

theorem Supports.all_gaps (h : Supports K p s q r) (hv : p * s * q < r ^ 2) :
    r + 2 ≤ p * s ∧ r + 2 ≤ p * q ∧ r + 2 ≤ s * q :=
  ⟨h.pair_gap hv, h.swapSQ.pair_gap (by rwa [mul_right_comm]),
    h.swapPS.swapSQ.pair_gap (by rw [mul_comm _ p, ← mul_assoc]; exact hv)⟩

theorem Supports.bond_ceiling (h : Supports K p s q r) (hr : 2 ≤ r) (hv : p * s * q < r ^ 2) :
    q + 2 ≤ r := by
  by_contra! he
  have h₁ := Nat.mul_le_mul_right q (h.pair_gap hv)
  have h₂ := Nat.mul_le_mul_left r (show r ≤ q + 1 by omega)
  rw [Nat.add_mul] at h₁
  rw [Nat.mul_add, Nat.mul_one] at h₂
  rw [pow_two] at hv
  omega

theorem Supports.all_ceilings (h : Supports K p s q r) (hr : 2 ≤ r)
    (hv : p * s * q < r ^ 2) : p + 2 ≤ r ∧ s + 2 ≤ r ∧ q + 2 ≤ r :=
  ⟨h.swapPS.swapSQ.bond_ceiling hr (by rw [mul_comm _ p, ← mul_assoc]; exact hv),
    h.swapSQ.bond_ceiling hr (by rwa [mul_right_comm]), h.bond_ceiling hr hv⟩

theorem Supports.volume_square_gap (h : Supports K p s q r) (hv : p * s * q < r ^ 2) :
    (r + 2) ^ 3 ≤ (p * s * q) ^ 2 := by
  obtain ⟨hp, hs, hq⟩ := h.all_gaps hv
  calc
    _ = (r + 2) * (r + 2) * (r + 2) := by ring
    _ ≤ (p * s) * (p * q) * (s * q) := Nat.mul_le_mul (Nat.mul_le_mul hp hs) hq
    _ = _ := by ring

/-- All three cuts together are strictly insufficient at the half-perimeter value. -/
theorem Supports.volume_square_strict (h : Supports K p s q r) (hr : 2 ≤ r) :
    r ^ 3 < (p * s * q) ^ 2 := by
  rcases lt_or_ge (p * s * q) (r ^ 2) with hv | hv
  · exact lt_of_lt_of_le (Nat.pow_lt_pow_left (show r < r + 2 by omega) (by decide))
      (h.volume_square_gap hv)
  · calc
      _ < r ^ 4 := Nat.pow_lt_pow_right hr (by decide)
      _ = (r ^ 2) ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hv 2

/-- A small sub-path triangle would have to have all edges at least three,
yet its product would have to be less than twenty-five. -/
theorem Supports.volume_ge_small (h : Supports K p s q r) (hr : 2 ≤ r) (hr' : r ≤ 5) :
    r ^ 2 ≤ p * s * q := by
  by_contra! hv
  obtain ⟨hps, _, hsq⟩ := h.all_gaps hv
  obtain ⟨hp, hs, hq⟩ := h.all_ceilings hr hv
  have hmin (a b : ℕ) (hb : b + 2 ≤ r) (hab : r + 2 ≤ a * b) : 3 ≤ a := by
    by_contra! he
    have hle := Nat.mul_le_mul_right b (show a ≤ 2 by omega)
    omega
  have hp' := hmin p s hs hps
  have hs' := hmin s q hq hsq
  have hq' := hmin q s hs (by rwa [mul_comm])
  have hlow := Nat.mul_le_mul (Nat.mul_le_mul hp' hs') hq'
  have hupp := Nat.pow_le_pow_left hr' 2
  omega


/-- Total cost for the three unit edges. -/
noncomputable def unitCost (p s q : ℕ) : ℝ := Real.log p + Real.log s + Real.log q

/-- The infimum is over exact extractions. Positive output level already
forces every edge dimension to be positive. -/
def unitCosts (K : Type*) [Field K] (r : ℕ) : Set ℝ :=
  {c | ∃ p s q, Supports K p s q r ∧ unitCost p s q = c}

noncomputable def minUnitCost (K : Type*) [Field K] (r : ℕ) : ℝ :=
  sInf (unitCosts K r)

theorem Supports.unitCost_eq_log (h : Supports K p s q r) (hr : 0 < r) :
    unitCost p s q = Real.log (↑(p * s * q) : ℝ) := by
  obtain ⟨hp, hs, hq⟩ := h.positive hr
  have hp' : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have hs' : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  have hq' : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  rw [unitCost, Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hp' hs') hq',
    Real.log_mul hp' hs']

theorem Supports.cost_ge_of_volume_ge (h : Supports K p s q r) (hr : 0 < r)
    (hv : r ^ 2 ≤ p * s * q) : 2 * Real.log r ≤ unitCost p s q := by
  rw [h.unitCost_eq_log hr]
  have he := Real.log_le_log (Nat.cast_pos.mpr (Nat.pow_pos hr (n := 2)))
    (Nat.cast_le.mpr hv)
  simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using he

theorem Supports.cost_ge_of_near_saturated (h : Supports K p s q r) (hr : 0 < r)
    (hsat : p * s ≤ r + 1) : 2 * Real.log r ≤ unitCost p s q :=
  h.cost_ge_of_volume_ge hr (h.volume_ge_of_near_saturated hsat)

theorem Supports.gaps_of_cost_lt (h : Supports K p s q r) (hr : 0 < r)
    (hlt : unitCost p s q < 2 * Real.log r) :
    r + 2 ≤ p * s ∧ r + 2 ≤ p * q ∧ r + 2 ≤ s * q :=
  h.all_gaps (lt_of_not_ge fun hv => hlt.not_ge (h.cost_ge_of_volume_ge hr hv))

theorem Supports.cost_strict (h : Supports K p s q r) (hr : 2 ≤ r) :
    (3 / 2 : ℝ) * Real.log r < unitCost p s q := by
  have hr' : 0 < r := by omega
  rw [h.unitCost_eq_log hr']
  have he := Real.log_lt_log (Nat.cast_pos.mpr (Nat.pow_pos hr' (n := 3)))
    (Nat.cast_lt.mpr (h.volume_square_strict hr))
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at he
  simp only [Nat.cast_ofNat] at he
  linarith

/-- The minimum exists because costs are logarithms of positive integers. -/
theorem minUnitCost_isLeast (K : Type*) [Field K] (hr : 0 < r) :
    IsLeast (unitCosts K r) (minUnitCost K r) := by
  classical
  have hex : ∃ n : ℕ, ∃ p s q, Supports K p s q r ∧ p * s * q = n :=
    ⟨_, _, _, _, supports_path K r, rfl⟩
  obtain ⟨p, s, q, hp, he⟩ := Nat.find_spec hex
  have hm : IsLeast (unitCosts K r) (unitCost p s q) := by
    refine ⟨⟨p, s, q, hp, rfl⟩, ?_⟩
    rintro c ⟨p', s', q', hp', rfl⟩
    have hle := Nat.find_min' hex ⟨p', s', q', hp', rfl⟩
    rw [hp.unitCost_eq_log hr, hp'.unitCost_eq_log hr]
    obtain ⟨ha, hb, hc⟩ := hp.positive hr
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos ha hb) hc))
      (Nat.cast_le.mpr (he.trans_le hle))
  rw [minUnitCost, hm.csInf_eq]
  exact hm

theorem minUnitCost_le_path (K : Type*) [Field K] (hr : 0 < r) :
    minUnitCost K r ≤ 2 * Real.log r := by
  have he := (minUnitCost_isLeast K hr).2
    (show unitCost r 1 r ∈ unitCosts K r from ⟨_, _, _, supports_path K r, rfl⟩)
  simpa [unitCost, two_mul] using he

theorem minUnitCost_strict (K : Type*) [Field K] (hr : 2 ≤ r) :
    (3 / 2 : ℝ) * Real.log r < minUnitCost K r := by
  obtain ⟨p, s, q, h, he⟩ := (minUnitCost_isLeast K (show 0 < r by omega)).1
  rw [← he]
  exact h.cost_strict hr

/-- The path construction exactly minimizes unit cost for levels two
through five, uniformly over the ground field. -/
theorem minUnitCost_eq_small (K : Type*) [Field K] (hr : 2 ≤ r) (hr' : r ≤ 5) :
    minUnitCost K r = 2 * Real.log r := by
  have hr₀ : 0 < r := by omega
  refine le_antisymm (minUnitCost_le_path K hr₀) ?_
  obtain ⟨p, s, q, h, he⟩ := (minUnitCost_isLeast K hr₀).1
  rw [← he]
  exact h.cost_ge_of_volume_ge hr₀ (h.volume_ge_small hr hr')

end QGCT.TensorPricing.Triangle
