module

public import QGCT.Masking.PolynomialMask

/-!
# Exact matching of translated samples under polynomial masking

Fix the translation of the argument word. Interpolate the desired
changes to the mask on the translated sample and add the interpolating
polynomial to the translation of the coefficient words. This is an
involution, and works for all slots of the sample simultaneously.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

variable {m k ℓ : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K] (b : BinaryBasis m K)

/-- Add a coefficient offset depending on the final word, leaving that
word unchanged. -/
def adjust (δ : BitString m → Fin k → K) (a : BitString (k*m+m)) : BitString (k*m+m) :=
  shift (pack (fun j => (encode b).symm (δ (argumentWord k m a) j)) (fun _ => false)) a

@[simp] theorem argumentWord_adjust (δ : BitString m → Fin k → K) (a : BitString (k*m+m)) :
    argumentWord k m (adjust b δ a) = argumentWord k m a := by
  rw [adjust, argumentWord_shift, argumentWord_pack]
  funext i
  simp [shift]

theorem coefficients_adjust (δ : BitString m → Fin k → K) (a : BitString (k*m+m)) :
    coefficients b k (adjust b δ a) =
      fun i => coefficients b k a i + δ (argumentWord k m a) i := by
  rw [adjust, coefficients_shift]
  funext i
  simp [coefficients]

theorem adjust_involutive (δ : BitString m → Fin k → K) :
    Function.Involutive (adjust b δ) := by
  intro a
  rw [adjust,argumentWord_adjust]
  funext i
  simp only [adjust,shift,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem adjust_evaluation (δ : BitString m → Fin k → K)
    (a x : BitString (k*m+m)) (r : Fin m) :
    evaluationBit b r k (shift (adjust b δ a) x) =
      (evaluationBit b r k (shift a x) ^^
        coord b r (evaluate (δ (argumentWord k m a)) (encode b (argumentWord k m (shift a x))))) := by
  have hy : argumentWord k m (shift (adjust b δ a) x) = argumentWord k m (shift a x) := by
    rw [argumentWord_shift,argumentWord_adjust,argumentWord_shift]
  have hz : coefficients b k (shift (adjust b δ a) x) =
      fun i => coefficients b k (shift a x) i + δ (argumentWord k m a) i := by
    rw [coefficients_shift, coefficients_adjust, coefficients_shift]
    funext i
    exact (add_assoc _ _ _).symm
  rw [evaluationBit, hy, hz, evaluate_add, coord_add]
  rfl

/-- An exact transport matching every output in a fixed translated
sample, with repeated sample points allowed. -/
theorem exists_sample_match (r : Fin m) (f g : BooleanFunction m) (hk : ℓ ≤ k)
    (xs : Fin ℓ → BitString (k*m+m)) :
    ∃ e : Equiv.Perm (BitString (k*m+m)), Function.Involutive e ∧
      (∀ a, argumentWord k m (e a) = argumentWord k m a) ∧
      ∀ a i, masked b r k f (shift a (xs i)) = masked b r k g (shift (e a) (xs i)) := by
  let ys (v : BitString m) (i : Fin ℓ) := shift v (argumentWord k m (xs i))
  let target (y : K) := setCoord b r (f ((encode b).symm y) ^^ g ((encode b).symm y))
  choose δ hδ using fun v => exists_evaluate_eq (fun i => encode b (ys v i)) hk target
  refine ⟨(adjust_involutive b δ).toPerm _, adjust_involutive b δ,
    argumentWord_adjust b δ, fun a i => ?_⟩
  change _ = masked b r k g (shift (adjust b δ a) (xs i))
  let y := argumentWord k m (shift a (xs i))
  have he : evaluate (δ (argumentWord k m a)) (encode b y) = target (encode b y) :=
    hδ (argumentWord k m a) i
  have hy : argumentWord k m (shift (adjust b δ a) (xs i)) = y := by
    rw [argumentWord_shift,argumentWord_adjust]
    rfl
  rw [masked, masked, adjust_evaluation, hy, he]
  simp only [target,Equiv.symm_apply_apply,coord_setCoord,Bool.xor_assoc,Bool.xor_self,
    Bool.xor_false]
  rfl

/-- The distribution of every Boolean statistic of up to `k` translated
outputs is independent of the hidden mask. -/
theorem masked_sum_eq {A : Type*} [AddCommMonoid A] (r : Fin m) (f g : BooleanFunction m)
    (hk : ℓ ≤ k) (xs : Fin ℓ → BitString (k*m+m)) (test : BitString ℓ → A) :
    ∑ a, test (fun i => masked b r k f (shift a (xs i))) =
      ∑ a, test (fun i => masked b r k g (shift a (xs i))) := by
  obtain ⟨e,_,_,he⟩ := exists_sample_match b r f g hk xs
  exact Fintype.sum_equiv e _ _ fun a => congrArg test (funext (he a))

theorem masked_agreement (r : Fin m) (k : ℕ) (f g : BooleanFunction m) :
    Agreement (masked b r k f) (masked b r k g) k := by
  intro ℓ hk xs
  exact masked_sum_eq b r f g hk xs (fun x => ∏ i, sign (x i))

end QGCT.Masking
