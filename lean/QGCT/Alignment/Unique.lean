module

public import QGCT.Alignment.Rank

/-!
# The unique fanout-preserving alignment and its rank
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

/-- The basis change must intertwine the witness table while preserving
the physical operation of copying basis labels. -/
def Aligns (o : I) (g : I → Bool) (U : GL I K) : Prop :=
  transportCopy U (copyTensor K I) = copyTensor K I ∧
    table K (reference o g) * U.val = table K (source o g)

theorem align_iff (ho : g o = false) (U : GL I K) :
    Aligns K o g U ↔ U = basisPerm K (shuffle ho) := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := (mem_copyStabilizer_iff _).mpr h.1
    have ht := h.2
    rw [basisPerm_val] at ht
    have hp : ∀ i, source o g i = reference o g (p i) := by
      intro i
      funext j
      have e := congrArg (fun A : Matrix I I K => A j i) ht
      simp only [mul_basisMap_apply,table_entry] at e
      cases h₁ : source o g i j <;> cases h₂ : reference o g (p i) j <;> simp_all only
        [Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero]
    exact congrArg _ (Equiv.ext (congrFun (forced ho p hp)))
  · rintro rfl
    exact ⟨(mem_copyStabilizer_iff _).mp ⟨_,rfl⟩,align_matrix K ho⟩

theorem unique (ho : g o = false) : ∃! U, Aligns K o g U :=
  ⟨basisPerm K (shuffle ho),(align_iff K ho _).mpr rfl,fun y hy => (align_iff K ho y).mp hy⟩

theorem align_rank (ho : g o = false) {U : GL I K} (h : Aligns K o g U) :
    (1 - U.val).rank = Phase.count g := by
  rw [(align_iff K ho U).mp h, basisPerm_val]
  exact defect K ho

theorem table_rank (ho : g o = false) :
    (table K (reference o g) - table K (source o g)).rank = Phase.count g := by
  have h : table K (reference o g) - table K (source o g) =
      table K (reference o g) * (1 - basisMap K (shuffle ho)) := by
    rw [mul_sub,mul_one,align_matrix]
  rw [h]
  refine le_antisymm ((rank_mul_le_right _ _).trans (defect K ho).le) ?_
  calc
    _ = (mask K g).rank := (mask_rank K g).symm
    _ = (table K (reference o g) * (1 - basisMap K (shuffle ho)) * mask K g).rank :=
      congrArg Matrix.rank (recover K ho).symm
    _ ≤ _ := rank_mul_le_left _ _
end QGCT.Alignment
