module

public import QGCT.Masking.QueryVectorGLWaves

/-!
# Relative eigenvalues of a scaled projection complement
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

variable {P : Matrix I I ℂ} {a : ℝ}

theorem scaled_projection (hP : P*P = (a:ℂ) • P) (ha : 2 ≤ a) :
    IsUnit (1-P) ∧ EigenCap (1-P) (a-1) := by
  constructor
  · have hn : 1-(a:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast (show (1:ℝ)≠a by linarith))
    have hl : (1-P) * P = (1-(a:ℂ)) • P := by
      rw [sub_mul,one_mul,hP,sub_smul,one_smul]
    have hh : (1-P)*(1+(1-(a:ℂ))⁻¹ • P)=1 := by
      rw [mul_add,mul_one,Matrix.mul_smul,hl,inv_smul_smul₀ hn,sub_add_cancel]
    exact ⟨⟨_,_,hh,mul_eq_one_comm.mp hh⟩,rfl⟩
  intro z x hx he
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at he
  have hv : P *ᵥ x = (1-z) • x := by
    rw [sub_smul,one_smul,← he,sub_sub_cancel]
  have hl : ((1-z)*(1-z)) • x = ((a:ℂ)*(1-z)) • x := by
    rw [mul_smul,mul_smul,← hv,← Matrix.smul_mulVec (a:ℂ),← hP,
      ← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,hv]
  have hh : ((1-z)-a) * (1-z) = 0 := by
    rw [sub_mul,sub_eq_zero]
    exact smul_left_injective ℂ hx hl
  rcases mul_eq_zero.mp hh with h|h
  · have hz : z = -((a-1:ℝ):ℂ) := by
      rw [Complex.ofReal_sub,Complex.ofReal_one]
      linear_combination -h
    rw [hz,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  rw [← sub_eq_zero.mp h,norm_one]
  linarith

namespace SignTable

variable {M : Type*} [Fintype M] [DecidableEq M] [Fintype J]
    (χ : SignTable J) (e : I ≃ J × M) {S : Finset J}

theorem projected_cap (hs : 0<S.card) (hl : 2*S.card ≤ Fintype.card J) :
    IsUnit (1-χ.projected e S) ∧
      EigenCap (1-χ.projected e S) ((Fintype.card J:ℝ)/S.card-1) := by
  apply scaled_projection
  · push_cast
    exact χ.projected_sq e S
  apply (le_div_iff₀ (by positivity : (0:ℝ)<S.card)).mpr
  exact_mod_cast hl

end SignTable


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
