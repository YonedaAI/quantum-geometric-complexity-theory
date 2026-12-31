module

public import QGCT.Masking.BinaryField
public import QGCT.Masking.Interpolation

/-!
# Polynomial masks on a packed Boolean cube

The input consists of `k` binary words of coefficients and one final
word at which to evaluate the polynomial. The output is a chosen bit
of the evaluation, toggled by an arbitrary function of the last word.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

variable {m k : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The first `k*m` input wires, split into `k` words. -/
def coefficientWords (k m : ℕ) (x : BitString (k*m+m)) : Fin k → BitString m :=
  fun i j => x (Fin.castAdd m (finProdFinEquiv (i,j)))

/-- The final `m` input wires. -/
def argumentWord (k m : ℕ) (x : BitString (k*m+m)) : BitString m :=
  fun i => x (Fin.natAdd (k*m) i)

def pack (z : Fin k → BitString m) (y : BitString m) : BitString (k*m+m) :=
  Fin.append (fun j => z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) y

@[simp] theorem coefficientWords_pack (z : Fin k → BitString m) (y : BitString m) :
    coefficientWords k m (pack z y) = z := by
  funext i j
  simp only [coefficientWords,pack,Fin.append_left,Equiv.symm_apply_apply]

@[simp] theorem argumentWord_pack (z : Fin k → BitString m) (y : BitString m) :
    argumentWord k m (pack z y) = y := by
  funext j
  simp [argumentWord,pack,Fin.append_right]

@[simp] theorem pack_words (x : BitString (k*m+m)) :
    pack (coefficientWords k m x) (argumentWord k m x) = x := by
  unfold pack coefficientWords argumentWord
  simp only [Prod.mk.eta, Equiv.apply_symm_apply, Fin.append_castAdd_natAdd]

theorem argumentWord_shift (a x : BitString (k*m+m)) :
    argumentWord k m (shift a x) = shift (argumentWord k m a) (argumentWord k m x) := rfl

variable (b : BinaryBasis m K)

/-- The coefficient vector encoded by the initial input blocks. -/
def coefficients (k : ℕ) (x : BitString (k*m+m)) : Fin k → K :=
  fun i => encode b (coefficientWords k m x i)

theorem coefficients_shift (a x : BitString (k*m+m)) :
    coefficients b k (shift a x) =
      fun i => coefficients b k x i + coefficients b k a i := by
  funext i
  exact encode_shift b (coefficientWords k m a i) (coefficientWords k m x i)

/-- The unmasked output bit of polynomial evaluation. -/
def evaluationBit (r : Fin m) (k : ℕ) (x : BitString (k*m+m)) : Bool :=
  coord b r (evaluate (coefficients b k x) (encode b (argumentWord k m x)))

def masked (r : Fin m) (k : ℕ) (f : BooleanFunction m) : BooleanFunction (k*m+m) :=
  fun x => evaluationBit b r k x ^^ f (argumentWord k m x)

@[simp] theorem masked_false (r : Fin m) (k : ℕ) :
    masked b r k (fun _ => false) = evaluationBit b r k := by
  funext x
  simp [masked]

/-- Pinning all coefficients to zero exposes the entire mask table. -/
@[simp] theorem masked_zero (r : Fin m) (k : ℕ) (f : BooleanFunction m) (x : BitString m) :
    masked b r k f (Fin.append (fun _ => false) x) = f x := by
  change masked b r k f (pack (fun _ => fun _ => false) x) = _
  have hz : coefficients b k (pack (fun _ => fun _ => false) x) = fun _ => 0 := by
    funext i
    simp [coefficients]
  simp [masked, evaluationBit, hz]

theorem masked_injective (r : Fin m) (k : ℕ) : Function.Injective (masked b r k) := by
  intro f g he
  funext x
  simpa using congrFun he (Fin.append (fun _ => false) x)

end QGCT.Masking
