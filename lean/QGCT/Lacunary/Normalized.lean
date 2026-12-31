module

public import QGCT.Lacunary.State

/-!
# Normalizing the factorial tail without changing a positive-level reading
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion
namespace QGCT.Lacunary

variable (M : ℕ)

def remainder := 1 - ∑' j, base M j

theorem remainder_nonneg : 0 ≤ remainder M :=
  sub_nonneg.mpr (hasSum_le (base_le M) (summable M).hasSum normalized)

def tilted : Law where
  prob j := base M j + if j = 2*M+1 then remainder M else 0
  nonneg j := add_nonneg (base_pos M j).le (by split; exact remainder_nonneg _; exact le_rfl)
  total := by
    have h := (summable M).hasSum.add (hasSum_ite_eq (2*M+1) (remainder M))
    rw [show (∑' j, base M j) + remainder M = 1 by unfold remainder; ring] at h
    exact h

theorem tilted_pos (j : ℕ) : 0 < (tilted M).prob j :=
  add_pos_of_pos_of_nonneg (base_pos _ _) (by split; exact remainder_nonneg _; exact le_rfl)

theorem preserved {j : ℕ} (h : j < M) : (tilted M).prob j = mass j := by
  simp [tilted,base,gap,h,show j ≠ 2*M+1 by omega,mass]

theorem transfer (s : Bool) (i d : ℕ) :
    observe (tilted M).vector s i (d+1) = response M (stream s i) (d+1) := by
  refine (output _ _ _ _).unique ((response_sum _ _ _).congr_fun fun j => ?_)
  by_cases h : j = 2*M+1
  · subst j
    rw [silent,step,vanishes (Nat.succ_pos _),zero_div,mul_zero,mul_zero]
  simp [tilted,h]

theorem active (s : Bool) {i : ℕ} {A : Set Word} (hi : Decides i A) :
    AlgebraicIndependent ℚ (fun d : Active s i => observe (tilted M).vector s i (d.val+1)) := by
  simp only [transfer]
  exact active_sums s hi M

end QGCT.Lacunary
