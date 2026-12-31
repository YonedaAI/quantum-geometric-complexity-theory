module

public import QGCT.Masking.QueryWords
public import QGCT.Masking.QueryWalsh
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Composition of two reflections in a reversible query word

Conjugating the sign flip on a measurement projection by a query
word costs exactly twice as many calls. With the reflection in the
initial ray this gives a rotation whose angle is independent of the
unknown shift whenever the acceptance probability is invariant.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Module.End ℂ H} {x : H}

def flipMap (P : Module.End ℂ H) : Module.End ℂ H := 1 - (P+P)

theorem flip_apply (P : Module.End ℂ H) (x : H) :
    flipMap P x = x - (P x + P x) := rfl

theorem flip_involution (hp : P.IsSymmetricProjection) : Function.Involutive (flipMap P) := by
  intro v
  have hi : P (P v) = P v := DFunLike.congr_fun hp.isIdempotentElem v
  rw [flip_apply,flip_apply,map_sub,map_add,hi]
  abel

def flip (hp : P.IsSymmetricProjection) : Gate H :=
  reflection _ (flip_involution hp) (LinearMap.IsSymmetric.one.sub
    (hp.isSymmetric.add hp.isSymmetric))

theorem flip_inner (hp : P.IsSymmetricProjection) (hx : ‖x‖ = 1) :
    inner ℂ x (flip hp x) = ((1 - 2 * prob P x:ℝ):ℂ) := by
  have hi : P (P x) = P x := DFunLike.congr_fun hp.isIdempotentElem x
  have he : inner ℂ x (P x) = (prob P x:ℂ) := by
    have ht := hp.isSymmetric x (P x)
    rw [hi] at ht
    rw [← ht,inner_self_eq_norm_sq_to_K,prob,← ht,inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  change inner ℂ x (flipMap P x) = _
  rw [flip_apply,inner_sub_right,inner_add_right,he,inner_self_eq_norm_sq_to_K,hx]
  push_cast
  ring

def reflectRay (x : H) : Gate H := (Submodule.span ℂ {x}).reflection

theorem ray_formula (hx : ‖x‖ = 1) (y : H) :
    reflectRay x y = inner ℂ x y • x + inner ℂ x y • x - y := by
  rw [reflectRay,Submodule.reflection_singleton_apply,hx,two_smul]
  simp

theorem ray_fixed (hx : ‖x‖ = 1) : reflectRay x x = x := by
  rw [ray_formula hx,inner_self_eq_norm_sq_to_K,hx]
  simp

def conjugateFlip (hp : P.IsSymmetricProjection) (U : Gate H) : Gate H :=
  (U.trans (flip hp)).trans U.symm

theorem conjugate_involution (hp : P.IsSymmetricProjection) (U : Gate H) :
    Function.Involutive (conjugateFlip hp U) := by
  intro v
  simp only [conjugateFlip,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [show flip hp (flip hp (U v)) = U v from flip_involution hp (U v)]
  exact U.symm_apply_apply _

theorem conjugate_inner (hp : P.IsSymmetricProjection) (U : Gate H) (hx : ‖x‖ = 1) :
    inner ℂ x (conjugateFlip hp U x) = ((1-2*prob P (U x):ℝ):ℂ) := by
  rw [← U.inner_map_map x,conjugateFlip,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.trans_apply,
    flip_inner hp ((U.norm_map x).trans hx)]

def rotate (x : H) (R : Gate H) : Gate H := R.trans (reflectRay x)

theorem Word.rotate {O : X → Gate H} {t : ℕ} {U : X → Gate H}
    (hw : Word O t U) (ho : ∀ u, Function.Involutive (O u)) (hp : P.IsSymmetricProjection)
    (x : H) :
    Word O (t+t) (fun u => Coherent.rotate x (conjugateFlip hp (U u))) :=
  ((hw.append (.fixed (flip hp))).append (hw.inverse ho)).append (.fixed (reflectRay x))

end Coherent

end QGCT.Masking
