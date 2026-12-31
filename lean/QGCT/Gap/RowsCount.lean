module

public import QGCT.Gap.RowsRounds

/-!
# Finite-size bound from unrestricted successor chains
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}
variable {q d b : ℕ} {r L : ℝ} {J : Finset (Fin k)}

theorem sum_tested (q : ℕ) :
    (∑ d ∈ range (2*q), tested q d) = 3*(q:ℝ)^2+q := by
  rw [two_mul q,sum_range_add]
  have h₁ : (∑ d ∈ range q, tested q d) =
      ∑ _d ∈ range q, 2*(q:ℝ) := by
    exact sum_congr rfl fun d hd => ite_eq_left (mem_range.mp hd)
  have h₂ : (∑ d ∈ range q, tested q (q+d)) =
      ∑ d ∈ range q, (2*(q:ℝ)-2*d) := by
    apply sum_congr rfl
    intro i _
    rw [tested,ite_eq_right (by omega)]
    push_cast
    ring
  rw [h₁,h₂,sum_sub_distrib,sum_const,← mul_sum,sum_index,card_range,nsmul_eq_mul]
  ring

def yieldPerPair (q : ℕ) : ℝ :=
  (11*(q:ℝ)^2 + 13*q - q*Real.sqrt (2*q))/2

theorem sum_charge (q : ℕ) :
    (∑ d ∈ range (2*q), charge q d) = yieldPerPair q := by
  unfold charge yieldPerPair
  rw [sum_sub_distrib,sum_add_distrib,← sum_div,sum_tested,
    sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

def lower (m k q : ℕ) : ℝ := (residue m k q:ℝ)-1 + k*((k:ℝ)-1)*yieldPerPair q

theorem goal_zero (m k q : ℕ) : goal m k q 0 = lower m k q := by
  simp [goal,sum_charge,lower]

theorem credit (hk : 2 ≤ k) (hm : k*block q ≤ m) :
    Credit (directedHamiltonian m) (lower m k q) := by
  obtain ⟨C,h⟩ := coloring_at hk hm
  rw [← goal_zero]
  exact (Enough.initial h hk hm).credit

theorem price (hk : 2 ≤ k) (hm : k*block q ≤ m) :
    lower m k q ≤ maximumPrice {directedHamiltonian m} :=
  (credit hk hm).price

theorem reserve (hk : 2 ≤ k) (hm : k*block q ≤ m) (R N : ℕ) :
    N*lower m k q ≤ (reserveCost {directedHamiltonian m} R N:ℝ) :=
  (credit hk hm).reserve R N

end QGCT.Gap.Slices.Cut.Rows
