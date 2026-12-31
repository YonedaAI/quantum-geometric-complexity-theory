module

public import QGCT.Masking.QueryVectorGLRectangle

/-!
# Commuting the pooled operator with all unsigned Frobenius shifts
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
namespace Fiber


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)


omit [Fintype Q] [DecidableEq Q] in
theorem trivial_probe (a : H) : probeParameter h (fun _ : W => false) a = 1 := by
  have he : phaseUnit (fun _ : W => false) = 1 := by
    apply Units.ext
    ext i j
    by_cases h : i=j
    · subst i
      simp [Phase.matrix]
    simp [Phase.matrix,h]
  simp [probeParameter_active,he]

theorem trivial_frob :
    (probeFrob h s (fun _ : W => false)).val =
      twistedTensor (inputSlots Q (frob K p l)) (fun _ => (1 : Matrix W W ℂ)) := by
  ext x y
  rw [probeFrob,CosetSection.induce_entry,twistedTensor_apply]
  simp [trivial_probe]
  rfl

variable {J : Type*} [DecidableEq J]

omit [Fintype W] [DecidableEq W] [DecidableEq Q] in
theorem pooled_tensor (g : W → J) :
    pooled ℂ (fun x : Q → W => g ∘ x) =
      twistedTensor (1 : Equiv.Perm Q) (fun _ => pooled ℂ g) := by
  ext y x
  simp only [pooled_apply,twistedTensor_apply,Equiv.Perm.one_apply,
    prod_ite_zero,prod_const_one,mem_univ,forall_const,funext_iff,Function.comp_apply]

theorem pooled_shift (g : W → J)
    (B : GL (Q → W) ℂ) (hB : B.val = 1 - pooled ℂ (fun x => g ∘ x)) :
    Commute B (probeFrob h s (fun _ : W => false)) := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,hB,trivial_frob,pooled_tensor,sub_mul,mul_sub,
    twistedTensor_mul,twistedTensor_mul]
  simp


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
