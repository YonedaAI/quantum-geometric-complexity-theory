module

public import QGCT.Masking.QueryVectorGLCyclic
public import QGCT.Cycles.RoutePrice

/-!
# The rank of a finite-order correction from the full character sum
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

def average (A : Matrix I I ℂ) (n : ℕ) :=
  (n:ℂ)⁻¹ • ∑ j ∈ range n, A^j

theorem killed (h : A^n = 1) :
    (A - 1) * average A n = 0 := by
  rw [average,Matrix.mul_smul,mul_geom_sum,h,sub_self,smul_zero]

theorem fixed {x : I → ℂ} (hx : x ∈ LinearMap.ker (A-1).mulVecLin) :
    A *ᵥ x = x := by
  rw [LinearMap.mem_ker,mulVecLin_apply,Matrix.sub_mulVec,one_mulVec,sub_eq_zero] at hx
  exact hx

theorem restored {x : I → ℂ} (hn : n ≠ 0)
    (hx : x ∈ LinearMap.ker (A-1).mulVecLin) : average A n *ᵥ x = x := by
  have he (j : ℕ) : A^j *ᵥ x = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',← mulVec_mulVec,ih,fixed hx]
  rw [average,Matrix.smul_mulVec,Matrix.sum_mulVec]
  simp only [he,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:ℂ) ≠ 0),one_smul]

theorem image_fixed (h : A^n = 1) (x : I → ℂ) :
    average A n *ᵥ x ∈ LinearMap.ker (A-1).mulVecLin := by
  rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_mulVec,killed h,zero_mulVec]

theorem projected (h : A^n = 1) (hn : n ≠ 0) :
    average A n * average A n = average A n := by
  apply mulVecLin_injective
  apply LinearMap.ext
  intro x
  rw [mulVecLin_apply,mulVecLin_apply,← mulVec_mulVec,restored hn (image_fixed h x)]

theorem dimensions (h : A^n = 1) (hn : n ≠ 0) :
    (A-1).rank + (average A n).rank = Fintype.card I := by
  have he : LinearMap.range (average A n).mulVecLin = LinearMap.ker (A-1).mulVecLin := by
    ext x
    exact ⟨fun ⟨y,hy⟩ => hy ▸ image_fixed h y,fun hx => ⟨x,restored hn hx⟩⟩
  have hd := LinearMap.finrank_range_add_finrank_ker (A-1).mulVecLin
  rw [← he,finrank_range_mulVecLin,finrank_range_mulVecLin,Module.finrank_pi] at hd
  exact hd

theorem character (h : A^n = 1) (hn : n ≠ 0) :
    (∑ j ∈ range n, (A^j).trace) + (n:ℂ) * ((A-1).rank:ℂ) =
      n * (Fintype.card I:ℂ) := by
  have hd : ((A-1).rank:ℂ) + ((average A n).rank:ℂ) = (Fintype.card I:ℂ) :=
    by exact_mod_cast dimensions h hn
  rw [← CyclicProjection.projected_trace (projected h hn),average,
    Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul] at hd
  rw [← hd]
  have hx : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp
  ring
end QGCT.Return
