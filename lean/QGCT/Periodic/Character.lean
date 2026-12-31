module

public import QGCT.Periodic.Fixed
public import QGCT.Langlands.ArithmeticFrobenius
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Short-word Frobenius characters

The character is the trace on the entire space. No distinguished
vector or additional projection is needed for these scaled moments.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Matrix FiniteField QGCT.Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology

variable {A : Type*} [Fintype A] [DecidableEq A] (x : A → ℕ) (L : ℕ)

def action (B : Type*) [Fintype B] [DecidableEq B] : Equiv.Perm B →* GL B ℂ :=
  MonoidHom.toHomUnits (G := Equiv.Perm B) (M := Matrix B B ℂ) Matrix.permMatrixHom

def operator : GL (Space x L) ℂ := action _ (rot x L)⁻¹

theorem finite_order : operator x L ^ period L = 1 := by
  rw [operator,← map_pow,inv_pow,returns,inv_one,map_one]

theorem values (n : ℕ) : (operator x L ^ n).val = (rot x L ^ n).permMatrix ℂ := by
  rw [operator,← map_pow,inv_pow]
  change (((rot x L ^ n)⁻¹)⁻¹).permMatrix ℂ = _
  rw [inv_inv]

theorem power_trace {d : ℕ} (hd : 0 < d) (hl : d ≤ L) :
    (operator x L ^ d).val.trace = ∑ a, (x a : ℂ) ^ d := by
  rw [values,trace_permutation,count x hd hl]
  push_cast
  rfl

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def representation : Gal(Extension k p (period L) / k) →* GL (Space x L) ℂ :=
  parameter k p (period L) (operator x L) (finite_order x L)

theorem frobenius :
    representation x L k p (frob k p (period L)) = operator x L :=
  parameter_frob _ _ _ _ _

theorem local_trace (P : Place k) (hl : degree P ≤ L) :
    (representation x L k p (localFrob k p (period L) P)).val.trace =
      ∑ a, (x a : ℂ) ^ degree P := by
  rw [localFrob,map_pow,frobenius]
  exact power_trace x L (degree_pos P) hl

theorem affine :
    HasProd (fun P : Place k => inverseFactor
      (representation x L k p (localFrob k p (period L) P)).val (degree P))
      (affineDenominator (Nat.card k) (operator x L).val) := by
  simpa only [frobenius] using
    affine_parameter_hasProd k p (period L) (representation x L k p)

end QGCT.Periodic
