module

public import QGCT.Prefix.Factor

/-!
# A rank-two probability table when the accuracy margin may vanish
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Matrix

/-- A column beyond the visible order receives its own largest index. -/
def columnNumber (j : Fin (m+1)) :=
  if cutoff D j.val ≤ c then rowNumber D c m (cutoff D j.val) else (seen D c m).card+1

theorem columnNumber_bounds (j : Fin (m+1)) :
    1 ≤ columnNumber D c m j ∧ columnNumber D c m j ≤ (seen D c m).card+1 := by
  unfold columnNumber
  split
  · rename_i hj
    have h := (mem_seen D c m).mpr ⟨⟨j.val, Nat.le_of_lt_succ j.isLt,rfl⟩,hj⟩
    exact ⟨card_pos.mpr ⟨_,mem_filter.mpr ⟨h,le_rfl⟩⟩,(rowNumber_le D c m _).trans (by omega)⟩
  omega

theorem columnNumber_iff (i : Fin (c+1)) (j : Fin (m+1)) :
    columnNumber D c m j ≤ rowNumber D c m i.val ↔ cutoff D j.val ≤ i.val := by
  unfold columnNumber
  split
  · rename_i hj
    exact compare_number D c m ((mem_seen D c m).mpr
      ⟨⟨j.val, Nat.le_of_lt_succ j.isLt,rfl⟩,hj⟩) _
  have := rowNumber_le D c m i.val
  omega

def margin (s : ℕ) := (s:ℝ)/(2*s+1)
def slope (s a b : ℕ) := ((s:ℝ)+1+a-b)/(2*s+1)

theorem margin_lt (s : ℕ) : margin s < 1/2 := by
  rw [margin,div_lt_iff₀ (by positivity)]
  linarith

theorem slope_bounds {s a b : ℕ} (ha : a ≤ s) (hb : 1 ≤ b) (hc : b ≤ s+1) :
    slope s a b ∈ Set.Icc (0:ℝ) 1 ∧
      |slope s a b - (if b ≤ a then 1 else 0)| ≤ margin s := by
  have hr : (a:ℝ) ≤ s := by exact_mod_cast ha
  have hl : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hu : (b:ℝ) ≤ s+1 := by exact_mod_cast hc
  have h₀ : 0 ≤ (a:ℝ) := by positivity
  have hp : (0:ℝ) < 2*s+1 := by positivity
  have hz : 0 ≤ slope s a b := div_nonneg (by linarith) hp.le
  have ho : slope s a b ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨⟨hz,ho⟩,?_⟩
  split
  · rename_i h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ho),slope,margin]
    have h' : (b:ℝ) ≤ a := by exact_mod_cast h
    field_simp
    linarith
  rename_i h
  rw [sub_zero,abs_of_nonneg hz,slope,margin,div_le_div_iff_of_pos_right hp]
  have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
  linarith
end QGCT.Prefix
