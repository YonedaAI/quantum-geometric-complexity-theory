module

public import QGCT.Masking.QueryVectorGLGrouping

/-!
# Removing the diagonal of a disjoint union of all-ones blocks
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

variable {L : Type*} [DecidableEq L] {g : I → L}

def pooled (K : Type*) [Field K] (g : I → L) : Matrix I I K :=
  (1 : Matrix L L K).submatrix g g

omit [Fintype I] [DecidableEq I] in
theorem pooled_apply (g : I → L) (x y : I) :
    pooled K g y x = if g y=g x then 1 else 0 := Matrix.one_apply

omit [Fintype I] [DecidableEq I] in
theorem rank_pooled [Finite I] [Fintype L] (g : I → L) : (pooled K g).rank ≤ Fintype.card L := by
  apply ((1 : Matrix L L K).rank_submatrix_le_of_finite_width g g).trans
  rw [Matrix.rank_one]

def averaged (K : Type*) [Field K] (g : I → L) : Matrix I I K :=
  Matrix.of fun y x => pooled K g y x / ((#(labelClass g (g x)):K)-1)

omit [DecidableEq I] in
theorem pooled_avg [CharZero K] (h : Partitioned F g) :
    pooled K g * averaged K g = pooled K g + averaged K g := by
  ext y x
  let m := #(labelClass g (g x))
  let q := ((m:K)-1)⁻¹
  have he : (pooled K g * averaged K g) y x =
      ∑ z ∈ labelClass g (g x), pooled K g y x * q := by
    rw [Matrix.mul_apply,labelClass,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : g z = g x
    · simp [averaged,pooled_apply,hz,q,m,div_eq_mul_inv]
    simp [averaged,pooled_apply,hz]
  have hm : (m:K) - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show m≠1 from ne_of_gt (h.2 (g x))))
  rw [he,sum_const,nsmul_eq_mul,Matrix.add_apply]
  change (m:K) * (pooled K g y x * ((m:K)-1)⁻¹) =
    pooled K g y x + pooled K g y x / ((m:K)-1)
  field_simp
  ring

theorem pooled_unit [CharZero K] (h : Partitioned F g) :
    IsUnit (1 - pooled K g) := by
  have hh : (1 - pooled K g) * (1 - averaged K g) = 1 := by
    rw [sub_mul,one_mul,mul_sub,mul_one,pooled_avg h]
    abel
  exact ⟨⟨_,_,hh,mul_eq_one_comm.mp hh⟩,rfl⟩

theorem pooled_off (h : Partitioned F g) (x y : I) (he : F x = F y) :
    (1 - pooled K g) y x = 0 := by
  rw [Matrix.sub_apply,Matrix.one_apply,pooled_apply]
  by_cases hy : y=x
  · simp [hy]
  simp [hy,show g y≠g x from fun hn => hy (h.1 _ _ he.symm hn)]


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
