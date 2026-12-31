module

public import QGCT.Return.Residual

/-!
# A nonzero return amplitude forces an actual time-ordered path
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
open scoped Fin.CommRing
variable {I K X α : Type*} [Fintype I] [DecidableEq I] [Field K]
    {L : ℕ} [NeZero L] {t : I → Fin L} {A : Matrix I I K}

variable [Fintype X] [DecidableEq X] {D : Network α X} {S : Set α} {π : Equiv.Perm X}
    {M : Matrix (Row D) (Row D) K}

theorem walks (h : LabelSupport ((labels D π).source S) ((labels D π).target S) M)
    (s : X) (k : ℕ) (hk : k ≤ D.length) (x : Row D) (hx : (M^k) (0,s) x ≠ 0) :
    x.1.val=k ∧ x.2 ∈ reached S D s k := by
  induction k generalizing x with
  | zero =>
    have he : (0,s) = x := by
      by_contra hn
      simp [hn] at hx
    rw [← he,reached_zero]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply] at hx
    obtain ⟨⟨i,z⟩,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨hi,hz'⟩ := ih (Nat.le_of_succ_le hk) _ (left_ne_zero_of_mul hz)
    have hi' : i = ⟨k,Nat.lt_succ_of_lt hk⟩ := Fin.ext hi
    subst i
    obtain ⟨j,y⟩ := x
    have hh := (h _ _ (right_ne_zero_of_mul hz)).symm
    rw [target_eq,cylinder_step D π k hk,source_tag,source_tag] at hh
    have hj : j = ⟨k+1,Nat.lt_succ_of_le hk⟩ := (congrArg (fun u => u.1.1) hh).symm
    subst j
    rw [reached_next S D s hk]
    refine ⟨rfl,z,hz',?_⟩
    exact congrArg (fun u => (u.1.2,u.2)) hh

theorem closed_walk (h : LabelSupport ((labels D π).source S) ((labels D π).target S) M)
    (s : X) (hx : (M^(D.length+1)) (0,s) (0,s) ≠ 0) :
    π.symm s ∈ reach S D {s} := by
  rw [pow_succ,Matrix.mul_apply] at hx
  obtain ⟨⟨i,z⟩,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨hi,hz'⟩ := walks h s D.length le_rfl _ (left_ne_zero_of_mul hz)
  have hi' : i = Fin.last D.length := Fin.ext hi
  subst i
  have hh := h _ _ (right_ne_zero_of_mul hz)
  rw [target_eq,cylinder_last,source_tag,source_tag] at hh
  have he : s = π z := congrArg (fun u => u.1.2) hh
  have ht : π.symm s = z := (Equiv.symm_apply_eq _).mpr he
  rw [ht,← reached_last]
  exact hz'

theorem blocked {s z : X} (hn : z ∉ reach S D {s}) {U : GL (Sites D z) K}
    (hu : Respects D s z S U) :
    (U.val ^ lap D z) (0,some s) (0,some s) = 0 := by
  by_contra hh
  have he := closed_walk (D:=bridge D z) (π:=exchange s) (S:=S) hu (some s) hh
  have hx : (Switching.exchange s).symm (some s) = none :=
    (Equiv.symm_apply_eq _).mpr (exchange_none s).symm
  rw [hx] at he
  exact bridge_obstruction hn he
end QGCT.Return
