module

public import QGCT.Gap.ParityBatch
public import QGCT.Gap.InversionBudget

/-!
# A constant batch period and growing optimal price budgets

Parity on 12·2^r−2 bits has exact period three. Yet every integer
NOT-only submodular price attaining that average has gate budget
divisible by 3·2^r, and every positive such multiple suffices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

def thirdHeight (r : ℕ) := 6*2^r-1

def thirdParity (r : ℕ) := parity (12*2^r-2)

theorem third_decrease (r : ℕ) : decrease (panel {thirdParity r}) = thirdHeight r := by
  rw [thirdParity,parity_decrease,thirdHeight]
  omega

theorem third_level (r : ℕ) : level (thirdHeight r) = r+2 := by
  apply (Nat.log_eq_iff (Or.inl (by omega))).mpr
  rw [thirdHeight,pow_succ 2 (r+2),pow_succ 2 (r+1),pow_succ]
  have hp := Nat.two_pow_pos r
  omega

theorem third_slots (r : ℕ) : slots (thirdHeight r) = 3*2^r := by
  have hp := Nat.two_pow_pos r
  rw [slots,thirdHeight]
  omega

theorem third_excess (r : ℕ) : excess (thirdHeight r) = 2*2^r := by
  have hp := Nat.two_pow_pos r
  rw [excess,third_level,thirdHeight,pow_succ 2 (r+1),pow_succ]
  omega

theorem third_period (r : ℕ) : period (thirdHeight r) = 3 := by
  rw [period,third_slots,third_excess,Nat.gcd_mul_right,show Nat.gcd 3 2 = 1 by decide,
    one_mul,Nat.mul_div_cancel _ (Nat.two_pow_pos r)]

theorem third_gap (r N b : ℕ) (hb : 0 < b) :
    ((inversionCost {thirdParity r} N : ℝ) = N*rate (inversionRules _) ∅ {thirdParity r}
      ↔ 3 ∣ N) ∧
    ((∃ p : SubmodPrice (12*2^r-2) b, Achieves {thirdParity r} p) ↔ 3*2^r ∣ b) := by
  constructor
  · rw [inversion_period (third_decrease r),third_period]
  have hp := Nat.two_pow_pos r
  rw [← third_slots]
  exact inversion_budget (third_decrease r) (by rw [third_excess]; omega)
    (by rw [third_excess,third_slots]; omega) hb

end QGCT.Gap.Slices
