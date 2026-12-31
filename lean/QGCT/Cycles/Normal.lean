module

public import QGCT.Cycles.TrackRank

/-!
# One labeling and a fixed permutation suffice

If a binary pool admits any transport at full visibility, one can label
each row by a representative of its static class and the given marks.
The second labeling is just a fixed permutation of the first. This
preserves every entry constraint, hence all ranks over all fields.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Marking

variable {I J L K : Type*}

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable {P : BinaryPool α I J} {T : Set α} {r : ℕ}

/-- The labels on the second side arise by moving the same row labels. -/
structure Form (α I : Type*) where
  fixed : I → I
  projection : ∀ x, fixed (fixed x)=fixed x
  mark : α → I → Bool
  move : Equiv.Perm I

def Form.pool (D : Form α I) : BinaryPool α I I where
  F := D.fixed
  G := D.fixed ∘ D.move
  left := D.mark
  right a := D.mark a ∘ D.move

theorem Form.target (D : Form α I) (S : Set α) (x : I) :
    D.pool.target S x = D.pool.source S (D.move x) := rfl

def chooseRow (F : I → J) (x : I) := (show ∃ y, F y=F x from ⟨x,rfl⟩).choose

theorem chosen (F : I → J) (x : I) : F (chooseRow F x)=F x :=
  (show ∃ y, F y=F x from ⟨x,rfl⟩).choose_spec

theorem choose_eq {F : I → J} {x y : I} : chooseRow F x=chooseRow F y ↔ F x=F y := by
  constructor
  · intro h
    rw [← chosen F x,h,chosen F y]
  intro h
  unfold chooseRow
  congr 1
  simp only [h]

theorem choose_idempotent (F : I → J) : ∀ x, chooseRow F (chooseRow F x)=chooseRow F x :=
  fun x => choose_eq.mpr (chosen F x)

theorem target_of_full {x y : I}
    (h : P.source Set.univ x=P.target Set.univ y) (S : Set α) :
    P.source S x=P.target S y := by
  have hn (a) : P.left a x=P.right a y := by
    simpa [BinaryPool.source,BinaryPool.target] using congrFun (congrArg Prod.snd h) a
  exact Prod.ext (show P.F x=P.G y from congrArg Prod.fst h) (funext fun a => by
    change (if a∈S then P.left a x else false)=(if a∈S then P.right a y else false)
    rw [hn])

variable [Fintype I] [DecidableEq I] [Field K]

theorem aligned (h : r∈ranks K P S) :
    ∃ e : Equiv.Perm I, ∀ i, P.source S (e i)=P.target S i := by
  obtain ⟨A,ha,_⟩ := h
  have hd := A.det_ne_zero
  rw [Matrix.det_apply] at hd
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hd
  have hp : ∏ i, A.val (e i) i ≠ 0 := fun hz => he (by rw [hz,smul_zero])
  refine ⟨e.symm,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [Equiv.symm_apply_apply]
  exact ha _ _ (prod_ne_zero_iff.mp hp j (mem_univ _))

theorem normalized (h : r∈ranks K P Set.univ) :
    ∃ D : Form α I, ∀ S : Set α, ∀ x y,
      D.pool.source S x=D.pool.target S y ↔ P.source S x=P.target S y := by
  obtain ⟨e,he⟩ := aligned h
  refine ⟨⟨chooseRow P.F,choose_idempotent _,P.left,e⟩,fun S x y => ?_⟩
  rw [← target_of_full (he y) S]
  simp only [BinaryPool.source,BinaryPool.target,Form.pool,Function.comp_apply,
    Prod.mk.injEq,choose_eq]

theorem same_ranks {Q : BinaryPool α I L}
    (he : ∀ x y, Q.source S x=Q.target S y ↔ P.source S x=P.target S y) :
    ranks K Q S=ranks K P S := by
  have hh (A : GL I K) : LabelSupport (Q.source S) (Q.target S) A.val ↔
      LabelSupport (P.source S) (P.target S) A.val :=
    ⟨fun h y x hx => (he x y).mp (h y x hx),fun h y x hx => (he x y).mpr (h y x hx)⟩
  simp only [ranks,hh]

end Marking

end Switching

end QGCT.Cycles
