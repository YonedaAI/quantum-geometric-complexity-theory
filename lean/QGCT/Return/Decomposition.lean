module

public import QGCT.Return.Read

/-!
# Unrestricted rank amplification for every matrix respecting the time labels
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

/-- No invertibility, characteristic or finite-order hypothesis is used. -/
def splitTimes (hg : Graded t A) :
    (Fin L → Times A) ≃ₗ[K] Times (A^L) where
  toFun y := ⟨combine t y,combine_fixed hg y⟩
  invFun x := fun a => ⟨spreadAt t A a x.val,spread_fixed hg x.property a⟩
  left_inv y := funext fun a => Subtype.ext (read_combined hg y a)
  right_inv x := Subtype.ext (funext fun i => read_zero hg x.val i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem amplification (hg : Graded t A) :
    finrank K (Times (A^L)) = L * finrank K (Times A) := by
  rw [← (splitTimes hg).finrank_eq,Module.finrank_pi_fintype]
  simp

theorem nullity (A : Matrix I I K) :
    (A-1).rank + finrank K (Times A) = Fintype.card I := by
  have hh := LinearMap.finrank_range_add_finrank_ker (A-1).mulVecLin
  rw [finrank_range_mulVecLin,Module.finrank_pi] at hh
  exact hh

theorem rank_identity (hg : Graded t A) :
    (A^L - 1).rank + (L-1) * Fintype.card I = L * (A-1).rank := by
  have h := nullity (A^L)
  rw [amplification hg] at h
  have hh := congrArg (L * ·) (nullity A)
  rw [Nat.mul_add] at hh
  have ht : (L-1)*Fintype.card I + Fintype.card I = L*Fintype.card I := by
    have h₁ : L-1+1=L := Nat.sub_add_cancel (NeZero.pos L)
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,h₁]
  omega
end QGCT.Return
