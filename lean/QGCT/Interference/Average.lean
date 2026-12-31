module

public import QGCT.Return.Circuit

/-!
# A canonical rational orthogonal projector for every stage
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} [Fintype X] [DecidableEq X] (S : Set α)

variable (g : Stage α X)

def block (x : X) := (univ.filter fun y => g.tag S y = g.tag S x)

@[simp] theorem mem_block (x y : X) :
    y ∈ block S g x ↔ g.tag S y = g.tag S x := by
  simp [block]

theorem positive (x : X) : 0 < (block S g x).card :=
  card_pos.mpr ⟨x,(mem_block S g x x).mpr rfl⟩

theorem same {x y : X} (h : g.tag S x = g.tag S y) : block S g x = block S g y := by
  ext w
  rw [mem_block,mem_block,h]

def mean : Matrix X X ℚ := .of fun y x =>
  if g.tag S x = g.tag S y then ((block S g y).card : ℚ)⁻¹ else 0

theorem nonneg (y x : X) : 0 ≤ mean S g y x := by
  simp only [mean,of_apply]
  split <;> positivity

theorem linked (y x : X) :
    0 < mean S g y x ↔ g.tag S x = g.tag S y := by
  have hp := positive S g y
  simp only [mean,of_apply]
  split <;> simp_all

theorem symmetric (y x : X) : mean S g y x = mean S g x y := by
  by_cases h : g.tag S x = g.tag S y
  · simp [mean,h,same S g h]
  simp [mean,h,Ne.symm h]

theorem projector : mean S g * mean S g = mean S g := by
  ext y x
  have hp : ((block S g y).card : ℚ) ≠ 0 := by
    exact_mod_cast (positive S g y).ne'
  have he (z : X) :
      mean S g y z * mean S g z x =
        if g.tag S z = g.tag S y then ((block S g y).card : ℚ)⁻¹ * mean S g y x else 0 := by
    by_cases h : g.tag S z = g.tag S y
    · simp [mean,h,same S g h]
    simp [mean,h]
  rw [Matrix.mul_apply]
  simp_rw [he]
  rw [←sum_filter, sum_const,nsmul_eq_mul]
  change ((block S g y).card : ℚ) * _ = _
  rw [←mul_assoc,mul_inv_cancel₀ hp,one_mul]

def projection := (algebraMap ℚ ℂ).mapMatrix (mean S g)

theorem proj_square : projection S g * projection S g = projection S g := by
  rw [projection,← map_mul,projector]

theorem adjoint : (projection S g)ᴴ = projection S g := by
  ext i j
  simp [projection,conjTranspose_apply,symmetric S g j i]
end QGCT.Interference
