module

public import QGCT.Masking.QueryVectorGLBlocks

/-!
# Feasibility and necessary distance for references avoiding all matching labels
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

/-- Every coefficient at a matching label pair vanishes. -/
def Avoids (F G : I → J) (V : Matrix I I K) :=
  ∀ x y, F x = G y → V y x = 0

theorem Avoids.permutation (hv : Avoids F G U.val) :
    ∃ e : Equiv.Perm I, ∀ i, F i ≠ G (e i) := by
  have hd : U.val.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit).ne_zero
  rw [Matrix.det_apply] at hd
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hp : ∏ i, U.val (e i) i ≠ 0 := fun hz => he (by rw [hz,smul_zero])
  exact ⟨e,fun i h => (prod_ne_zero_iff.mp hp) i (mem_univ _) (hv _ _ h)⟩

omit [DecidableEq I] in
theorem LabelSupport.multiply_avoids {B : Matrix I I K} {H : I → J}
    (hu : LabelSupport F G B) (hv : Avoids H F V) :
    Avoids H G (B * V) := by
  intro x y he
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro t _
  by_cases ht : B y t = 0
  · rw [ht,zero_mul]
  rw [hv _ _ (he.trans (hu _ _ ht).symm),mul_zero]

variable [DecidableEq J]

theorem LabelSupport.capacity (hu : LabelSupport F G U.val) {D : GL I K}
    (hv : Avoids F G D.val) (a : J) :
    2*#(labelClass F a) ≤ Fintype.card I := by
  have hh : Avoids F F (U⁻¹*D).val := hu.inv.multiply_avoids hv
  obtain ⟨e,he⟩ := hh.permutation
  have hl : #(labelClass F a) ≤ #(labelClass F a)ᶜ := by
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro x hx
    exact mem_compl.mpr fun hm => he x
      ((mem_filter.mp hx).2.trans (mem_filter.mp hm).2.symm)
  rw [card_compl] at hl
  have ht : #(labelClass F a) ≤ Fintype.card I := card_le_univ _
  omega

theorem LabelSupport.class_lower (hu : LabelSupport F G U.val) (a : J)
    (hv : ∀ x ∈ labelClass F a, ∀ y, G y = a → V y x = 0) :
    #(labelClass F a) ≤ (U.val-V).rank := by
  apply hu.below (fun b => if b = a then (1:ℕ) else 0)
  intro x hx y hy
  have he : F x = a := (mem_filter.mp hx).2
  have hn : G y ≠ a := fun h => hy (hv _ hx _ h)
  simp [he,hn]

theorem LabelSupport.avoids_lower (hu : LabelSupport F G U.val)
    (hv : Avoids F G V) (a : J) :
    #(labelClass F a) ≤ (U.val-V).rank :=
  hu.class_lower a fun _ hx _ h => hv _ _ ((mem_filter.mp hx).2.trans h.symm)

variable {a : J}

theorem LabelSupport.avoids_witness [CharZero K] (hu : LabelSupport F G U.val)
    (ha : Largest F a) (hs : 2*#(labelClass F a) ≤ Fintype.card I) :
    ∃ V : GL I K, Avoids F G V.val ∧ (U.val-V.val).rank = #(labelClass F a) := by
  obtain ⟨g,hg⟩ := ha.partition hs
  obtain ⟨B,hB⟩ := pooled_unit (K:=K) hg
  have hv : Avoids F G (U*B).val := by
    apply hu.multiply_avoids
    rw [hB]
    exact pooled_off hg
  refine ⟨U*B,hv,le_antisymm ?_ (hu.avoids_lower hv a)⟩
  have he : U.val-(U*B).val = U.val * pooled K g := by
    rw [Units.val_mul,hB,mul_sub,mul_one,sub_sub_cancel]
  rw [he]
  apply (Matrix.rank_mul_le_right ..).trans
  simpa using (rank_pooled (K:=K) g)

theorem LabelSupport.avoids_iff [CharZero K] (hu : LabelSupport F G U.val)
    (ha : Largest F a) :
    (∃ V : GL I K, Avoids F G V.val) ↔ 2*#(labelClass F a) ≤ Fintype.card I := by
  constructor
  · rintro ⟨_,hv⟩
    exact hu.capacity hv a
  intro hs
  obtain ⟨V,hV,_⟩ := hu.avoids_witness ha hs
  exact ⟨V,hV⟩

/-- Exact cost of forcing every matching label pair to vanish. -/
theorem LabelSupport.avoids_minimum [CharZero K] (hu : LabelSupport F G U.val)
    (ha : Largest F a) (hs : 2*#(labelClass F a) ≤ Fintype.card I) :
    IsLeast {z | ∃ V : GL I K, Avoids F G V.val ∧ (U.val-V.val).rank = z}
      #(labelClass F a) := by
  refine ⟨hu.avoids_witness ha hs,?_⟩
  rintro _ ⟨_,hv,rfl⟩
  exact hu.avoids_lower hv a

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
