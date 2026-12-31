module

public import QGCT.Return.Orbit

/-!
# Periodic conjugacy at an arbitrary degree detects exactly one rank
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

theorem align (d L : ℕ) (h : 0 < L) :
    d * (L / Nat.gcd L d) = L * (d / Nat.gcd L d) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left d h)
  rw [mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left L d),
    mul_left_comm (Nat.gcd L d) L,Nat.mul_div_cancel' (Nat.gcd_dvd_right L d),Nat.mul_comm]

theorem at_multiple (d j : ℕ) (he : IsConj (U^d) (V^d)) :
    (U.val^(d*j)).trace = (V.val^(d*j)).trace := by
  rw [←Units.val_pow_eq_pow_val,←Units.val_pow_eq_pow_val,pow_mul,pow_mul]
  obtain ⟨T,hT⟩ := isConj_iff.mp he
  rw [← hT,← MulAut.conj_apply,← map_pow,MulAut.conj_apply,Units.val_mul,
    Units.val_mul, Matrix.trace_units_conj]

theorem order_power (d : ℕ) (h : U^(L+L) = 1) : (U^d)^(L+L) = 1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,h,one_pow]

variable [NeZero L] {u v : I → Fin L}

theorem powered (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V^(L+L) = 1) (d : ℕ) :
    IsConj (U^d) (V^d) ↔
      Even (d / Nat.gcd L d) ∨ (U.val-1).rank = (V.val-1).rank := by
  constructor
  · intro h
    by_cases he : Even (d / Nat.gcd L d)
    · exact Or.inl he
    have hh := at_multiple d (L / Nat.gcd L d) h
    rw [align _ _ (NeZero.pos _), power_odd (value_period hU) he,
      power_odd (value_period hV) he] at hh
    exact Or.inr ((trace_rank_iff hu hv hU hV).mp hh)
  intro h
  rw [isConj_iff_traces (Nat.add_pos_left (NeZero.pos L) L).ne'
    (order_power d hU) (order_power d hV)]
  intro j _
  rw [←pow_mul,←pow_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  apply trace_same hu hv hU hV
  exact h.imp_left (fun he => even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans
    (return_exponent_dvd (NeZero.pos _) d j)))

theorem rigid (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V^(L+L) = 1) :
    IsConj U V ↔ (U.val-1).rank = (V.val-1).rank := by
  simpa using powered hu hv hU hV 1
end QGCT.Return
