module

public import QGCT.Gap.RowsStrip
public import QGCT.Gap.RowsParityTransfer

/-!
# An error bound independent of the block width

The ideal bound is the sum of the two-copy expression for each
pair and the one-copy expression for a possible leftover. The
loss is bounded by a cubic in the batch size times the number
of ordered pairs of distinct colors.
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

def ideal (N m k q : ℕ) :=
  (↑(N/2:ℕ):ℝ)*total 2 m k q + (↑(N%2:ℕ):ℝ)*total 1 m k q

def errorCap (N k : ℕ) : ℝ := k*((k:ℝ)-1)*lossCap (N/2)

theorem pair_sandwich (hk : 2 ≤ k) (b m q : ℕ) :
    total (2*b) m k q ≤ b*total 2 m k q ∧
    b*total 2 m k q ≤ total (2*b) m k q + k*((k:ℝ)-1)*lossCap b := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h)
  have h₁ := mul_le_mul_of_nonneg_left (pay_sum b q).1 hp
  have h₂ := mul_le_mul_of_nonneg_left (pay_sum b q).2 hp
  simp only [total,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [h₁,h₂]

theorem sandwich (hk : 2 ≤ k) (N m q : ℕ) :
    total N m k q ≤ ideal N m k q ∧
    ideal N m k q ≤ total N m k q + errorCap N k := by
  rw [total_split N m k q]
  obtain ⟨h₁,h₂⟩ := pair_sandwich hk (N/2) m q
  unfold ideal errorCap
  constructor <;> linarith only [h₁,h₂]

theorem exact_small (hk : 2 ≤ k) (hN : N ≤ 3) (m q : ℕ) :
    total N m k q = ideal N m k q := by
  obtain ⟨h₁,h₂⟩ := sandwich hk N m q
  have hh : errorCap N k = 0 := by
    simp [errorCap,lossCap,show N/2/2 = 0 by omega,tri]
  rw [hh,add_zero] at h₂
  exact le_antisymm h₁ h₂

theorem sharp (hk : 2 ≤ k) (hm : k*block q ≤ m) (N : ℕ) :
    Fund (directedHamiltonian m) N (ideal N m k q-errorCap N k) :=
  (funded hk hm N).mono (sub_le_iff_le_add.mpr (sandwich hk N m q).2)

theorem sharp_reserve (hk : 2 ≤ k) (hm : k*block q ≤ m) (N R : ℕ) :
    ideal N m k q ≤ (reserveCost {directedHamiltonian m} R N:ℝ) + errorCap N k :=
  sub_le_iff_le_add.mp ((sharp hk hm N).reserve R)

end QGCT.Gap.Slices.Cut.Rows
