module

public import QGCT.Alignment.Delta

/-!
# The alignment defect has exactly the witness rank over every field
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Alignment

open Cslib
variable {I : Type*} [LinearOrder I] {o i j : I} {g : I → Bool}

open Matrix GeometricComplexity
variable [Fintype I] (K : Type*) [Field K]

def center (o : I) : Matrix I I K :=
  1 - basisMap K (fun _ : I => o)

theorem center_mask (hi : i = o ∨ g i = true) (j : I) :
    (center K o * mask K g) j i = center K o j i := by
  rw [mask,mul_diagonal]
  rcases hi with rfl | hi
  · simp [center, Matrix.one_apply]
  · simp [hi]

theorem compress (ho : g o = false) :
    center K o * mask K g * (1 - basisMap K (shuffle ho)) =
    (1 - basisMap K (shuffle ho)) := by
  have aux : center K o * mask K g * (1 - basisMap K (shuffle ho)) =
      center K o * (1 - basisMap K (shuffle ho)) := by
    rw [mul_sub,mul_sub,mul_one,mul_one]
    ext j i
    simp only [Matrix.sub_apply, mul_basisMap_apply]
    by_cases hi : i = o ∨ g i = true
    · rw [center_mask K hi, center_mask K (remains ho hi)]
    push Not at hi
    simp [(fixed_iff ho hi.1).mpr (Bool.eq_false_iff.mpr hi.2)]
  rw [aux,center,sub_mul,one_mul,mul_sub,mul_one,basisMap_mul]
  simp [Function.comp_def]

theorem defect (ho : g o = false) :
    (1 - basisMap K (shuffle ho)).rank = Phase.count g := by
  refine le_antisymm ?_ (defect_lower K ho)
  calc
    _ = (center K o * mask K g * (1 - basisMap K (shuffle ho))).rank :=
      congrArg Matrix.rank (compress K ho).symm
    _ ≤ (mask K g).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    _ = Phase.count g := mask_rank K g
end QGCT.Alignment
