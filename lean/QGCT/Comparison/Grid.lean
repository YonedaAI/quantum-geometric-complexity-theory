module

public import QGCT.Comparison.Levels

/-!
# The squared comparison frequencies
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

open scoped Topology

def frequency (k : ℕ) := weight k ^ 2

theorem freq_nonneg (k : ℕ) : 0 ≤ frequency k := sq_nonneg _

theorem freq_lt (k : ℕ) : frequency k < 1 :=
  (pow_le_of_le_one (weight_nonneg k) (weight_lt k).le (by decide : 2 ≠ 0)).trans_lt (weight_lt k)

@[simp] theorem freq_zero : frequency 0 = 0 := by simp [frequency]

theorem ordered : StrictMono frequency := by
  intro i j hij
  have h : weight i < weight j := by
    unfold weight
    gcongr
  exact pow_lt_pow_left₀ h (weight_nonneg _) (by decide : 2 ≠ 0)

theorem freq_limit : Tendsto frequency atTop (𝓝 1) := by
  unfold frequency
  simpa only [one_pow] using weight_limit.pow 2

def grid (s : Bool) (i : ℕ) := frequency '' band s i

theorem in_grid {s : Bool} {i k : ℕ} : frequency k ∈ grid s i ↔ k ∈ band s i :=
  ordered.injective.mem_set_image

theorem grid_finite {A : Set Word} {i : ℕ} (hi : Decides i A) (s : Bool) :
    (grid s i).Finite ↔ Easy s A := by
  rw [← hi.finite_iff]
  exact ⟨fun h => h.of_finite_image ordered.injective.injOn,fun h => h.image _⟩

end QGCT.Comparison
