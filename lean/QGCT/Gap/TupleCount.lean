module

public import QGCT.Gap.TupleRead
public import Cslib.Computability.Circuit.Boolean.Shannon
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An explicit counting bound for the scalar readout

The gate labels of a shared De Morgan DAG need not be paid for
twice. Apply CSLib's factorial-corrected counting inequality and
keep an explicit additive eight bits per gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {s D : ℕ}

theorem power_factorial (s : ℕ) : s^s ≤ 3^s*s.factorial := by
  have hp : (s:ℝ)^s / s.factorial ≤ Real.exp s :=
    Real.pow_div_factorial_le_exp _ (by positivity) _
  have he : Real.exp s ≤ 3^s := by
    rw [← mul_one (s:ℝ),Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hs := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos s) :
    (0:ℝ) < s.factorial)).mp (hp.trans he)
  exact_mod_cast hs

theorem twice_le (s : ℕ) : 2*s ≤ 2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    cases s with
    | zero => decide
    | succ s => rw [pow_succ]; omega

theorem count (hm : m+1 ≤ s) (hs : s ≤ 2^D) :
    (Boolean.computableFunctions m s).ncard ≤ 2^((D+8)*s) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos s)
  apply (Boolean.card_computableFunctions_mul_factorial_le m s).trans
  have h₁ : s+1 ≤ 2^s := by have := twice_le s; omega
  have h₂ : m+s ≤ 2^s := by have := twice_le s; omega
  have h₃ : 5*(m+s+1)^2 ≤ 20*s^2 := by
    calc
      _ ≤ 5*(2*s)^2 := by gcongr; omega
      _ = 20*s^2 := by ring
  calc
    _ ≤ 2^s*(20*s^2)^s*2^s := by gcongr
    _ = (80*s)^s*s^s := by rw [← mul_pow,← mul_pow,← mul_pow]; congr 1; ring
    _ ≤ (80*s)^s*(3^s*s.factorial) := Nat.mul_le_mul_left _ (power_factorial s)
    _ = (240*s)^s*s.factorial := by rw [← mul_assoc,← mul_pow]; ring_nf
    _ ≤ (2^(D+8))^s*s.factorial := by
      have : 240*s ≤ 2^(D+8) := by rw [pow_add]; norm_num; omega
      gcongr
    _ = _ := by rw [pow_mul]

theorem small_iff {f : BooleanFunction m} :
    f ∈ Boolean.computableFunctions m s ↔ complexity interpretation (single f) ≤ s := by
  constructor
  · intro h
    obtain ⟨p,hp,hk⟩ := Boolean.mem_computableFunctions.mp h
    exact (complexity_le_of_computes p hp).trans hk
  intro h
  obtain ⟨p,hp,hk⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  exact Boolean.mem_computableFunctions.mpr ⟨p,hp,hk.trans_le h⟩

end QGCT.Gap.Tuple
