module

public import QGCT.Gap.RowsBalanced

/-!
# Square-root scale for every fixed batch size

Take k equal to the integer square root of m. For fixed N this
gives a leading coefficient (11N + N mod 2)/8 and a loss of
order m^(3/2) plus a linear term depending on N.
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

theorem finite (hk : 4 ≤ k) (hm : k^2 ≤ m) (N : ℕ) :
    Fund (directedHamiltonian m) N
      (leading N*(1-13/(k:ℝ))*(m:ℝ)^2 - m*(lossCap (N/2):ℝ)) := by
  obtain ⟨q,hl,hu⟩ := balance hk hm
  have h : 2 ≤ k := by omega
  have hs : (k:ℝ)^2 ≤ m := by exact_mod_cast hm
  have hk' : (0:ℝ) < k := by positivity
  have hx := balance_error hk' (Nat.cast_nonneg q) hs
    (by exact_mod_cast hl) (by exact_mod_cast hu)
  have h₁ : (k:ℝ)*(k-1) ≤ m := by linarith only [hk',hs]
  apply (sharp h hl N).mono
  apply sub_le_sub _ (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  apply le_trans _ (ideal_lower h hl N)
  linarith only [mul_le_mul_of_nonneg_left hx (leading_nonneg N)]

theorem fixed_batch (hm : 16 ≤ m) (N : ℕ) :
    Fund (directedHamiltonian m) N
      (leading N*(1-13/(Nat.sqrt m:ℝ))*(m:ℝ)^2 - m*(lossCap (N/2):ℝ)) := by
  apply finite
  · exact Nat.le_sqrt.mpr hm
  rw [sq]
  exact Nat.le_sqrt.mp le_rfl

theorem fixed_reserve (hm : 16 ≤ m) (N R : ℕ) :
    leading N*(1-13/(Nat.sqrt m:ℝ))*(m:ℝ)^2 ≤
      (reserveCost {directedHamiltonian m} R N:ℝ) + m*(lossCap (N/2):ℝ) :=
  sub_le_iff_le_add.mp ((fixed_batch hm N).reserve R)

end QGCT.Gap.Slices.Cut.Rows
