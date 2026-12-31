module

public import QGCT.Return.Cofinite

/-!
# A single public reference permutation for every realization question
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℂ} {n : ℕ}

variable {L : ℕ} [NeZero L] {u v : I → Fin L} {U V : GL I ℂ}

theorem clock_conjugate (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V.val^L = 1) :
    IsConj U V ↔ U.val^L = 1 := by
  constructor
  · intro h
    obtain ⟨T,hT⟩ := isConj_iff.mp h.symm
    rw [←hT,←Units.val_pow_eq_pow_val,←MulAut.conj_apply,←map_pow]
    have he : V^L = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,hV]
      rfl
    rw [he,map_one]
    rfl
  intro h
  have hV' : V^(L+L) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,pow_add,hV,one_mul]
    rfl
  rw [rigid hu hv hU hV',←trace_rank_iff hu hv hU hV',h,hV]

variable [Fintype X] [DecidableEq X] (D : Network α X) (z : X)

def reference : GL (Sites D z) ℂ :=
  basisPerm ℂ (cylinder (bridge D z) 1).symm

theorem reference_closed : (reference D z).val ^ lap D z = 1 :=
  perm_clock _ (bare _)

theorem reference_period : reference D z ^ period D z = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,period,pow_add,reference_closed,one_mul]
  rfl

theorem reference_graded : Graded (L:=lap D z) Prod.fst (reference D z).val :=
  cylinder_grade (supported (D:=bridge D z) (S:=(∅ : Set α)) (π:=1)
    (σ:=cylinder (bridge D z) 1) (fun _ => rfl))

variable {D z} {s : X} {S : Set α} {B : GL (Sites D z) ℂ}

theorem accepts_clock (hb : Respects D s z S B) (hp : B^(period D z) = 1) :
    IsConj B (reference D z) ↔ B.val^(lap D z) = 1 :=
  clock_conjugate (governs hb) (reference_graded D z) hp (reference_closed D z)

theorem path_of_clock (hb : Respects D s z S B) (hp : B.val^(lap D z) = 1) :
    z ∈ reach S D {s} := by
  by_contra h
  have hh := blocked h hb
  rw [hp,one_apply_eq] at hh
  exact one_ne_zero hh
end QGCT.Return
