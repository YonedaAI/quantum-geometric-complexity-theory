module

public import QGCT.Cycles.ContractLabel

/-!
# Deleting a forced row from an arbitrary finite index type
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Contract

variable {I J L K : Type*}

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable [Fintype I] [DecidableEq I]

variable [Field K] {P : BinaryPool α I J} {x y : I} {r : ℕ}

theorem reindex_mem [Fintype L] [DecidableEq L] (e : L ≃ I)
    (h : r∈ranks K P S) : r∈ranks K (P.reindex e) S := by
  obtain ⟨A,ha,rfl⟩ := h
  let f := Matrix.reindexAlgEquiv K K e.symm
  have hu : IsUnit (f A.val) := A.isUnit.map f
  refine ⟨hu.unit,fun i j hn => ha (e i) (e j) hn,?_⟩
  change (f A.val-1).rank=_
  rw [← map_one f,← map_sub]
  exact Matrix.rank_reindex e.symm e.symm _

theorem reindex_iff [Fintype L] [DecidableEq L] (e : L ≃ I) :
    r∈ranks K (P.reindex e) S ↔ r∈ranks K P S := by
  refine ⟨fun h => ?_,reindex_mem e⟩
  have he : (P.reindex e).reindex e.symm=P := by
    cases P
    simp [BinaryPool.reindex,Function.comp_def]
  simpa only [he] using reindex_mem e.symm h

def delete (P : BinaryPool α I J) (x : I) (t : {y // y≠x}) :=
  splice (P.reindex (Equiv.optionSubtypeNe x)) t

omit [Fintype I] in
@[simp] theorem delete_source (x : I) (t z : {y // y≠x}) :
    (delete P x t).source S z=P.source S z.val := rfl

omit [Fintype I] in
theorem delete_target (x : I) (t z : {y // y≠x}) :
    (delete P x t).target S z = P.target S (if z=t then x else z.val) := by
  change P.target S ((Equiv.optionSubtypeNe x) (if z=t then none else some z))=_
  split <;> rfl

theorem delete_iff (t : {y // y≠x}) (h : Locked P x t.val) (r : ℕ) :
    r∈ranks K P S ↔ ∃ s∈ranks K (delete P x t) S, r=s+1 := by
  rw [← reindex_iff (Equiv.optionSubtypeNe x)]
  apply splice_iff
  intro T
  obtain ⟨he,hs,ht⟩ := h T
  refine ⟨he,fun z hz => ?_,fun z hz => ?_⟩
  · exact (Equiv.optionSubtypeNe x).injective (hs _ hz)
  exact (Equiv.optionSubtypeNe x).injective (ht _ hz)

omit [Fintype I] in
theorem keep_locked {z w : I} (t : {y // y≠x}) (hx : Locked P x t.val)
    (hz : z≠x) (hw : w≠x) (h : Locked P z w) :
    Locked (delete P x t) ⟨z,hz⟩ ⟨w,hw⟩ := by
  have hn : (⟨w,hw⟩ : {y // y≠x}) ≠ t := by
    intro he
    have he' : w=t.val := congrArg Subtype.val he
    exact hz ((hx ∅).2.1 _ ((h ∅).1.trans (congrArg (P.target ∅) he')))
  intro T
  simp only [delete_source,delete_target,ite_eq_right hn]
  refine ⟨(h T).1,fun a ha => Subtype.ext ((h T).2.1 _ ha),fun a ha => ?_⟩
  have he := (h T).2.2 _ ha
  split at he
  · exact (hw he.symm).elim
  exact Subtype.ext he

end Contract

end Switching

end QGCT.Cycles
