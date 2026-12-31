module

public import QGCT.Gap.RowsOdd

/-!
# Combining the exact odd-copy gain and the analytic block estimate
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
variable {N : ℕ}

theorem pay_lower (N : ℕ) (hd : d < 2*q) :
    (N:ℝ)*charge q d ≤ pay N q d := by
  have h₁ : tested q d ≤ 2*(↑(2*q-d:ℕ):ℝ) := by
    rw [Nat.cast_sub hd.le]
    push_cast
    unfold tested
    split
    · rename_i h
      have hh : (d:ℝ) ≤ q := by exact_mod_cast h.le
      linarith only [hh]
    linarith only []
  have h₂ : tested q d ≤ (↑(2*q:ℕ):ℝ) := by
    push_cast
    unfold tested
    split
    · exact le_rfl
    rename_i h
    have hh : (q:ℝ) ≤ d := by exact_mod_cast le_of_not_gt h
    linarith only [hh]
  have hp := premium_lower h₂ h₁ (s := Real.sqrt (2*(q:ℝ))) (by push_cast; exact le_rfl)
  have hh := (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N)).trans (boost_premium N _ _)
  unfold pay charge
  linarith only [hh]

theorem total_lower (hk : 2 ≤ k) (N m q : ℕ) : N*lower m k q ≤ total N m k q := by
  have h : (N:ℝ)*yieldPerPair q ≤ ∑ d ∈ range (2*q), pay N q d := by
    rw [← sum_charge,mul_sum]
    exact sum_le_sum fun _ hd => pay_lower N (mem_range.mp hd)
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have h₂ := mul_le_mul_of_nonneg_left h
    (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h₁))
  unfold lower total
  linarith only [h₂]

theorem total_parity (hk : 2 ≤ k) (N m q : ℕ) :
    (↑(2*(N/2):ℕ):ℝ)*lower m k q + (N%2:ℕ)*total 1 m k q ≤ total N m k q := by
  rw [total_split N m k q]
  exact add_le_add_left (total_lower hk _ _ _) _

theorem batch_two (hk : 2 ≤ k) (hm : k*block q ≤ m) :
    2*((residue m k q:ℝ)-1)+k*((k:ℝ)-1)*(11*q^2+13*q) ≤
      (Branch.binCost {directedHamiltonian m} 2:ℝ) := by
  rw [← total_two]
  exact Nat.ceil_le.mp (funded hk hm 2).bound.binary

theorem batch_parity (hk : 2 ≤ k) (hm : k*block q ≤ m) (N R : ℕ) :
    (↑(2*(N/2):ℕ):ℝ)*lower m k q + (N%2:ℕ)*total 1 m k q ≤
      (reserveCost {directedHamiltonian m} R N:ℝ) :=
  (total_parity hk N m q).trans ((funded hk hm N).reserve R)

end QGCT.Gap.Slices.Cut.Rows
