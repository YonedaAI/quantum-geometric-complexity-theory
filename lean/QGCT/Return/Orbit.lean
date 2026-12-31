module

public import QGCT.Return.Circuit
public import QGCT.Langlands.ArithmeticSinglePlace

/-!
# Rigidity of periodic graded return operators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℂ} {n : ℕ}

open Langlands.Arithmetic
variable {L : ℕ} {U V : GL I ℂ}

theorem power_one {M : Type*} [Monoid M] {a : M} (h : a^(L+L) = 1)
    {j : ℕ} (he : Even j) : a^(L*j) = 1 := by
  obtain ⟨k,rfl⟩ := he
  rw [← two_mul,←mul_assoc,Nat.mul_comm L 2,two_mul,pow_mul,h,one_pow]

theorem power_odd {M : Type*} [Monoid M] {a : M} (h : a^(L+L) = 1)
    {j : ℕ} (he : ¬ Even j) : a^(L*j) = a^L := by
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp he
  rw [hk,mul_add,pow_add,power_one h (even_two_mul k),mul_one,one_mul]

theorem value_period (h : U^(L+L) = 1) : U.val^(L+L) = 1 := by
  rw [← Units.val_pow_eq_pow_val,h,Units.val_one]

variable [NeZero L] {u v : I → Fin L}

theorem trace_rank_iff (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V^(L+L) = 1) :
    (U.val^L).trace = (V.val^L).trace ↔ (U.val-1).rank = (V.val-1).rank := by
  have h := (return_character hu (value_period hU)).trans
    (return_character hv (value_period hV)).symm
  have hl : (2:ℂ) * L ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne _))
  constructor
  · intro he
    rw [he,add_right_inj,mul_right_inj' hl,Nat.cast_inj] at h
    exact h
  intro he
  rw [he,add_left_inj] at h
  exact h

theorem trace_same (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V^(L+L) = 1) {j : ℕ}
    (h : Even (j / Nat.gcd L j) ∨ (U.val-1).rank = (V.val-1).rank) :
    (U.val^j).trace = (V.val^j).trace := by
  by_cases hd : L ∣ j
  · rw [Nat.gcd_eq_left hd] at h
    conv_lhs => rw [← Nat.mul_div_cancel' hd]
    conv_rhs => rw [← Nat.mul_div_cancel' hd]
    by_cases he : Even (j/L)
    · rw [power_one (value_period hU) he,power_one (value_period hV) he]
    rw [power_odd (value_period hU) he,power_odd (value_period hV) he]
    exact (trace_rank_iff hu hv hU hV).mpr (h.resolve_left he)
  rw [vanishes hu hd,vanishes hv hd]
end QGCT.Return
