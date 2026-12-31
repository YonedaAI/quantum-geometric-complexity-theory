module

public import QGCT.Masking.QueryVectorGLMultiplicity

/-!
# A strict spectral endpoint enforces a larger rank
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

variable [Fintype J] [DecidableEq J] {A : GL I ℂ} {B : Matrix I I ℂ}

theorem LabelSupport.jump (ha : LabelSupport F G A.val) (hb : Avoids F G B)
    {q : ℝ} (hc : EigenCap (A.inv*B) q)
    (hJ : 0<Fintype.card J) (hq : q < (Fintype.card J:ℝ)-1) :
    Fintype.card I ≤ (Fintype.card J-1)*(A.val-B).rank := by
  have hh := ha.forced_eigenspace hb hJ
  have h0 : Module.End.eigenspace (A.inv*B).mulVecLin (1-Fintype.card J) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    by_contra he
    rw [Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at hx
    have hp := hc _ _ he hx
    have hn : (0:ℝ)≤(Fintype.card J:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hJ)
    have hs : 1 - (Fintype.card J:ℂ) = -(((Fintype.card J:ℝ)-1:ℝ):ℂ) := by
      push_cast
      ring
    rw [hs,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at hp
    exact hq.not_ge hp
  rw [h0] at hh
  simpa using hh


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
