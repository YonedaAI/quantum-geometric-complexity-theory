module

public import QGCT.Control.Transfer

/-!
# The least and greatest positive filter responses
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

open QGCT.Comparison QGCT.Spectral

def envelope (d : ℕ) := multiplier d 1

def base (d : ℕ) := multiplier d (frequency d)

theorem envelope_pos (d : ℕ) : 0 < envelope d := by
  unfold envelope multiplier
  exact prod_pos fun i _ => sub_pos.mpr (freq_lt i)

theorem base_pos (d : ℕ) : 0 < base d := positive le_rfl

theorem base_le {d k : ℕ} (h : d ≤ k) : base d ≤ multiplier d (frequency k) := by
  unfold base multiplier
  exact prod_le_prod₀ (fun _ hi => sub_nonneg.mpr (ordered (mem_range.mp hi)).le)
    (fun _ _ => sub_le_sub_right (ordered.monotone h) _)

theorem envelope_bound (d k : ℕ) : multiplier d (frequency k) ≤ envelope d := by
  rcases lt_or_ge k d with h|h
  · rw [vanishes h]
    exact (envelope_pos d).le
  unfold envelope multiplier
  exact prod_le_prod₀
    (fun _ hi => sub_nonneg.mpr (ordered ((mem_range.mp hi).trans_le h)).le)
    (fun _ _ => sub_le_sub_right (freq_lt k).le _)

theorem envelope_le_one (d : ℕ) : envelope d ≤ 1 := by
  unfold envelope multiplier
  exact prod_le_one₀ (fun _ _ => sub_nonneg.mpr (freq_lt _).le)
    (fun i _ => sub_le_self _ (freq_nonneg i))

theorem one_step (d : ℕ) : (1 - frequency d) * (d+1 : ℝ) ≤ 2 := by
  rw [frequency,weight_eq]
  field_simp
  linarith

theorem factorial (d : ℕ) : envelope d * d.factorial ≤ (2:ℝ)^d := by
  induction d with
  | zero => simp [envelope,multiplier]
  | succ d ih =>
    rw [show envelope (d+1) = envelope d * (1 - frequency d) from prod_range_succ _ _,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    have hp := (envelope_pos d).le
    have h := mul_le_mul_of_nonneg_left (one_step d)
      (mul_nonneg hp (Nat.cast_nonneg d.factorial))
    linarith

end QGCT.Control
