module

public import QGCT.Comparison.Grid

/-!
# Positive comparison frequencies have distinct integral powers

The reduced denominators increase while the values tend upward to
one from below. Their powers order the exponents in opposite ways.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison


variable {k l a b : ℕ}

theorem reduced (h : frequency k ^ a = frequency l ^ b) :
    (k+1)^(2*a) ∣ (l+1)^(2*b) := by
  rw [frequency,frequency,weight_eq,weight_eq,← pow_mul,← pow_mul,div_pow,div_pow,
    div_eq_div_iff (by positivity) (by positivity)] at h
  have he : k^(2*a) * (l+1)^(2*b) = l^(2*b) * (k+1)^(2*a) := by exact_mod_cast h
  have hc : Nat.Coprime (k+1) k := (Nat.coprime_self_add_right.mpr (by simp)).symm
  apply (hc.pow (2*a) (2*a)).dvd_of_dvd_mul_left
  rw [he]
  exact dvd_mul_left _ _

theorem no_cross (h : frequency k ^ a = frequency l ^ b) (hb : 0 < b) : l ≤ k := by
  by_contra! hl
  have hd := Nat.le_of_dvd (by positivity) (reduced h.symm)
  have hle : b < a := by
    by_contra! hh
    exact hd.not_gt ((Nat.pow_le_pow_right (Nat.succ_pos k)
      (Nat.mul_le_mul_left 2 hh)).trans_lt (Nat.pow_lt_pow_left (Nat.succ_lt_succ hl)
      (by positivity : 2*b ≠ 0)))
  exact ((pow_le_pow_of_le_one (freq_nonneg k) (freq_lt _).le hle.le).trans_lt
    (pow_lt_pow_left₀ (ordered hl) (freq_nonneg _) hb.ne')).ne h

theorem distinct_powers (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (h : frequency k ^ a = frequency l ^ b) : k = l ∧ a = b := by
  have hkl := le_antisymm (no_cross h.symm ha) (no_cross h hb)
  subst l
  have hp : 0 < frequency k := by simpa using (ordered hk)
  exact ⟨rfl,(pow_right_strictAnti₀ hp (freq_lt k)).injective h⟩

end QGCT.Comparison
