module

public import QGCT.Gap.InversionClassification
public import QGCT.Gap.InversionGap

/-!
# Exact batches can still require arbitrarily large price budgets

Parity on 4·(2^(r+1)−1) bits costs r+2 negations per copy for every
batch size. Yet a NOT-only submodular price achieves this integer
value at budget b>0 precisely when b is a multiple of 2^(r+1)−1.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting (coordinates)

theorem markov_budget_exact {n m b : ℕ} (F : BitString n → BitString m) (hb : 0 < b) :
    (∃ p : SubmodPrice n b, Achieves (coordinates F) p) ↔
      if excess (decrease F) = 0 then slots (decrease F) ≤ b+1 else slots (decrease F) ∣ b :=
  inversion_budget_iff (decrease_coordinates F) hb

def boundaryHeight (r : ℕ) := 2*(2^(r+1)-1)

def boundaryParity (r : ℕ) := parity (4*(2^(r+1)-1))

theorem boundary_decrease (r : ℕ) : decrease (panel {boundaryParity r}) = boundaryHeight r := by
  rw [boundaryParity,parity_decrease,boundaryHeight]
  omega

theorem boundary_level (r : ℕ) : level (boundaryHeight r) = r+1 := by
  apply (Nat.log_eq_iff (Or.inl (by omega))).mpr
  rw [boundaryHeight,pow_succ 2 (r+1),pow_succ]
  have hp := Nat.two_pow_pos r
  omega

theorem boundary_slots (r : ℕ) : slots (boundaryHeight r) = 2^(r+1)-1 := by
  have hp := Nat.two_pow_pos r
  rw [slots,boundaryHeight,pow_succ]
  omega

theorem boundary_excess (r : ℕ) : excess (boundaryHeight r) = slots (boundaryHeight r) := by
  have hp := Nat.two_pow_pos r
  rw [excess,boundary_level,boundary_slots,boundaryHeight,pow_succ]
  omega

theorem boundary_batch (r N : ℕ) : inversionCost {boundaryParity r} N = N*(r+2) := by
  rw [inversion_exact (boundary_decrease r),boundary_level,boundary_excess,
    Nat.mul_succ N (r+1)]
  congr 1
  have hp := slots_pos (boundaryHeight r)
  apply eq_of_forall_ge_iff
  intro c
  rw [ceilDiv_le_iff_le_mul hp,Nat.mul_comm N]
  exact ⟨fun he => Nat.le_of_mul_le_mul_left he hp,Nat.mul_le_mul_left _⟩

theorem boundary_rate (r : ℕ) :
    rate (inversionRules _) ∅ {boundaryParity r} = (r : ℝ)+2 := by
  rw [inversion_rate_formula (boundary_decrease r),boundary_level,boundary_excess,
    ← Nat.succ_mul,Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (slots_pos _)).ne']
  push_cast
  ring

theorem integral_gap (r b : ℕ) (hb : 0 < b) :
    (∀ N : ℕ, inversionCost {boundaryParity r} N = N*(r+2)) ∧
    rate (inversionRules _) ∅ {boundaryParity r} = (r : ℝ)+2 ∧
    ((∃ p : SubmodPrice (4*(2^(r+1)-1)) b, Achieves {boundaryParity r} p) ↔ 2^(r+1)-1 ∣ b) := by
  refine ⟨boundary_batch r,boundary_rate r,?_⟩
  rw [inversion_budget_iff (boundary_decrease r) hb,boundary_excess,
    ite_eq_right (slots_pos _).ne',boundary_slots]

end QGCT.Gap.Slices
