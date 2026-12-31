module

public import QGCT.Alignment.Active
public import QGCT.GeometricComplexity.CopyStabilizer

/-!
# Factor the active diagonal through the change of basis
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

def mask (g : I → Bool) : Matrix I I K :=
  diagonal fun j => if g j then 1 else 0

def table (v : I → I → Bool) : Matrix I I K :=
  Matrix.of fun j i => if v i j then 1 else 0

omit [LinearOrder I] [Fintype I] in
@[simp] theorem table_entry (v : I → I → Bool) (j i : I) :
    table K v j i = if v i j then 1 else 0 := rfl

theorem mask_rank (g : I → Bool) : (mask K g).rank = Phase.count g := by
  rw [mask,rank_diagonal,Fintype.card_subtype]
  unfold Phase.count Quantum.accepting
  congr 1
  exact filter_congr fun i _ => by cases g i <;> simp

theorem align_matrix (ho : g o = false) :
    table K (reference o g) * basisMap K (shuffle ho) = table K (source o g) := by
  ext j i
  simp [matches_row ho]

theorem recover (ho : g o = false) :
    table K (reference o g) * (1 - basisMap K (shuffle ho)) * mask K g = mask K g := by
  rw [mul_sub,mul_one,align_matrix]
  ext j i
  rw [mask,mul_diagonal, Matrix.sub_apply,table_entry,table_entry]
  by_cases h : g i = true
  · have hn : i ≠ o := by intro e; simp [e,ho] at h
    by_cases e : j = i
    · subst j
      simp [reference, source, h, hn]
    · have hlt : (j ≤ i) = (j < i) := propext ⟨fun t => lt_of_le_of_ne t e, le_of_lt⟩
      simp [reference,source,h,hn,hlt,diagonal_apply_ne _ e]
  · by_cases e : j = i
    · subst j
      simp [h]
    · simp [h,diagonal_apply_ne _ e]

theorem defect_lower (ho : g o = false) :
    Phase.count g ≤ (1 - basisMap K (shuffle ho)).rank := by
  calc
    _ = (mask K g).rank := (mask_rank K g).symm
    _ = (table K (reference o g) * (1 - basisMap K (shuffle ho)) * mask K g).rank :=
      congrArg Matrix.rank (recover K ho).symm
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end QGCT.Alignment
