module

public import QGCT.Control.Grid
public import QGCT.Control.Scale

/-!
# First witnesses give two-sided prices with exponential delay
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

open QGCT.Spectral QGCT.Comparison Real

variable (s : Bool) (i : ℕ) {d j k : ℕ}

theorem silence (h : ∀ a < j, stream s i a < d) :
    2*reading s i d ≤ (1/2:ℝ)^j * envelope d := by
  let f (a : ℕ) := mass a * multiplier d (sample s i a)
  have he : ∑ a ∈ range j, f a = 0 := by
    refine sum_eq_zero fun a ha => ?_
    change mass a * multiplier d (frequency (stream s i a)) = 0
    rw [vanishes (h a (mem_range.mp ha)),mul_zero]
  have hs : HasSum f (2*reading s i d) := by rw [read_eq]; exact read (data s i) _
  have ht := (hasSum_nat_add_iff' j).mpr hs
  rw [he,sub_zero] at ht
  exact hasSum_le (fun a => mul_le_mul_of_nonneg_left (envelope_bound d (stream s i (a+j)))
    (mass_pos _).le) ht ((Spectral.tail j).mul_right (envelope d))

theorem heard (h : d ≤ stream s i j) :
    mass j * base d ≤ 2 * reading s i d := by
  have ht := read (data s i) d
  have hl := sum_le_hasSum {j} (fun a _ => mul_nonneg (mass_pos _).le (bounds _ _).1) ht
  rw [sum_singleton] at hl
  rw [read_eq]
  exact (mul_le_mul_of_nonneg_left (base_le h) (mass_pos _).le).trans hl

theorem early_cost (h : ∀ a < j, stream s i a < d) (hk : Achieves (reading s i d) k) :
    (2:ℝ)^j ≤ k * envelope d := by
  have ht := read_interval s i d
  have hp := (necessary ht.1 ht.2 hk).trans
    (mul_le_mul_of_nonneg_left (silence s i h) (Nat.cast_nonneg k))
  rw [div_pow,one_pow,one_div,inv_mul_eq_div,← mul_div_assoc,le_div_iff₀ (by positivity),
    one_mul] at hp
  exact hp

theorem factorial_cost (h : ∀ a < j, stream s i a < d) (hk : Achieves (reading s i d) k) :
    2^j * d.factorial ≤ k * 2^d := by
  have hu := (mul_le_mul_of_nonneg_right (early_cost s i h hk) (Nat.cast_nonneg d.factorial))
  rw [mul_assoc (k:ℝ)] at hu
  exact_mod_cast hu.trans (mul_le_mul_of_nonneg_left (factorial d) (Nat.cast_nonneg k))

theorem sufficient_cost (h : d ≤ stream s i j)
    (hk : π/3 ≤ k * (mass j * base d)) : Achieves (reading s i d) k := by
  have ht := read_interval s i d
  apply sufficient ht.1 ht.2
  have hh := hk.trans (mul_le_mul_of_nonneg_left (heard s i h) (Nat.cast_nonneg k))
  linarith

theorem horizon (h : d ≤ stream s i j) :
    Achieves (reading s i d) ⌈π/3 / (mass j * base d)⌉₊ := by
  apply sufficient_cost s i h
  exact (div_le_iff₀ (mul_pos (mass_pos j) (base_pos d))).mp (Nat.le_ceil _)

end QGCT.Control
