module

public import QGCT.Frames.Error

/-!
# When both budgets have a common extremizer
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

/-- A real subspace with the same constant projection diagonal
in the standard and Walsh bases. -/
def Balanced (d r : ℕ) := ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = r ∧ Nonempty (Flat d ι)

theorem Balanced.attains (h : Balanced d r) (ha : 0 ≤ a) (hb : a*r ≤ B) :
    optimum d r (a * Real.sqrt (2^d)) ∈ possible d r B := by
  obtain ⟨ι, _, hc, ⟨F⟩⟩ := h
  exact F.realizes hc ha hb

theorem lower {e : ℝ} (he : e ∈ possible d r B)
    (hθ : a * Real.sqrt (2^d) ≤ 1) (hs : a*r = B ∨ a * Real.sqrt (2^d) = 1) :
    optimum d r (a * Real.sqrt (2^d)) ≤ e := by
  have h := lower_price he hθ
  have ht : credit r B (a * Real.sqrt (2^d)) (2^d) =
      r * (2*(a * Real.sqrt (2^d)) - (a * Real.sqrt (2^d))^2) := by
    rw [credit]
    rcases hs with rfl | hs
    · ring
    rw [hs]
    ring
  rw [ht, ← mul_assoc] at h
  exact sub_le_iff_le_add'.mpr h

theorem Balanced.minimum (h : Balanced d r) (hr : 0 < r) (hb : 0 ≤ B) :
    IsLeast (possible d r B) (optimum d r (min (B * Real.sqrt (2^d) / r) 1)) := by
  let s := Real.sqrt ((2:ℝ)^d)
  let a := min (B/r) (1/s)
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have hq : 0 < s := by unfold s; positivity
  have he : a*s = min (B*s/r) 1 := by
    have hh : B/r * s = B*s/r := by ring
    have hl : (1:ℝ)/s * s = 1 := div_mul_cancel₀ _ hq.ne'
    rcases le_total (B/r) (1/s) with h|h
    · have hs := mul_le_mul_of_nonneg_right h hq.le
      rw [hh,hl] at hs
      rw [show a = B/r from min_eq_left h, hh, min_eq_left hs]
    have hs := mul_le_mul_of_nonneg_right h hq.le
    rw [hh,hl] at hs
    rw [show a = 1/s from min_eq_right h, hl, min_eq_right hs]
  rw [← he]
  refine ⟨h.attains (by unfold a; positivity) ((le_div_iff₀ hp).mp (min_le_left ..)),
    fun _ hh => lower hh ((le_div_iff₀ hq).mp (min_le_right ..)) ?_⟩
  rcases le_total (B/r) (1/s) with h|h
  · left
    rw [show a = B/r from min_eq_left h, div_mul_cancel₀ _ hp.ne']
  right
  rw [show a = 1/s from min_eq_right h, div_mul_cancel₀ _ hq.ne']
end QGCT.Frames
