module

public import QGCT.Masking.QueryVectorCube

/-!
# All field characteristics are covered by a finite binary certificate list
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

namespace Cube

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def matrix (R : Type*) [Zero R] [One R] (B : I → I → Bool) :
    Matrix I I R := Matrix.of fun p => row R (B p)

theorem bound (B : I → I → Bool) :
    (matrix ℤ B).det.natAbs ≤ (Fintype.card I).factorial := by
  rw [Matrix.det_apply]
  apply (Int.natAbs_sum_le ..).trans
  apply le_trans (b:=∑ _ : Equiv.Perm I, (1:ℕ))
  · apply sum_le_sum
    intro σ _
    rw [Units.smul_def,smul_eq_mul,Int.natAbs_mul,Int.units_natAbs,one_mul,Int.natAbs_prod]
    apply prod_le_one
    intro i _
    simp [matrix,row]
    split <;> decide
  simp [Fintype.card_perm]

/-- Values beyond the absolute determinant bound give precisely the
same zero tests as characteristic zero. -/
def smallChar (K : Type*) [Field K] (n : ℕ) : Fin (n+1) :=
  if h : ringChar K ≤ n then ⟨ringChar K,Nat.lt_succ_of_le h⟩ else ⟨0,Nat.succ_pos _⟩

theorem smallChar_dvd (K : Type*) [Field K] {z : ℤ} (hz : z.natAbs ≤ n) :
    (smallChar K n).val ∣ z.natAbs ↔ (z:K)=0 := by
  rw [CharP.intCast_eq_zero_iff K (ringChar K),← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  unfold smallChar
  split
  · rfl
  · simp only [zero_dvd_iff]
    constructor
    · intro h
      rw [h]
      exact dvd_zero _
    intro h
    by_contra hu
    have hp := Nat.le_of_dvd (Nat.pos_of_ne_zero hu) h
    omega

theorem det_dvd (K : Type*) [Field K] (B : I → I → Bool) :
    (smallChar K (Fintype.card I).factorial).val ∣ (matrix ℤ B).det.natAbs ↔
      (matrix K B).det=0 := by
  rw [smallChar_dvd K (bound B),Int.cast_det]
  have he : (matrix ℤ B).map (fun x => (x:K)) = matrix K B := by
    ext i j
    simp [matrix,row]
  rw [he]

abbrev Code (I : Type*) [Fintype I] :=
  (I → I → Bool) × I × Fin ((Fintype.card I).factorial + 1)

def accepts (C : Code I) (v : I → Bool) :=
  C.2.2.val ∣ (matrix ℤ (Function.update C.1 C.2.1 v)).det.natAbs

def code (K : Type*) [Field K] (B : I → I → Bool) (a : I) : Code I :=
  (B,a,smallChar K _)

theorem accepts_iff (K : Type*) [Field K] (B : I → I → Bool) (a : I) (v : I → Bool) :
    accepts (code K B a) v ↔ ((matrix K B).updateRow a (row K v)).det = 0 := by
  rw [accepts,code,det_dvd]
  have he : matrix K (Function.update B a v) = (matrix K B).updateRow a (row K v) := by
    ext i j
    by_cases hi : i=a <;> simp [matrix,hi]
  rw [he]

end Cube

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
