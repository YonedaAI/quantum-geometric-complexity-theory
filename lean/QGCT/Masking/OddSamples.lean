module

public import QGCT.Masking.OddInterpolation
public import QGCT.Masking.Counting

/-!
# Simultaneous sample matches of twice the coefficient count

Odd evaluation has no constant term. Fixing the value of the hidden
function at zero therefore gives agreement for the entire sample,
including odd moments. Without this normalization the same construction
gives a common permutation up to a single global complement.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

variable {n m k ℓ : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : BinaryBasis m K) (r : Fin m)

def oddBit (k : ℕ) (x : BitString (k*m+m)) : Bool :=
  coord b r (oddEvaluate (coefficients b k x) (encode b (argumentWord k m x)))

def oddMasked (k : ℕ) (f : BooleanFunction m) : BooleanFunction (k*m+m) :=
  fun x => oddBit b r k x ^^ f (argumentWord k m x)

@[simp] theorem oddMasked_false (k : ℕ) :
    oddMasked b r k (fun _ => false) = oddBit b r k := by
  funext x
  simp [oddMasked]

@[simp] theorem oddMasked_zero (k : ℕ) (f : BooleanFunction m) (y : BitString m) :
    oddMasked b r k f (Fin.append (fun _ => false) y) = f y := by
  change oddMasked b r k f (pack (fun _ => fun _ => false) y) = _
  have hz : coefficients b k (pack (fun _ => fun _ => false) y) = fun _ => 0 := by
    funext i
    simp [coefficients]
  simp [oddMasked,oddBit,hz]

theorem oddMasked_injective (k : ℕ) : Function.Injective (oddMasked b r k) := by
  intro f g he
  funext y
  simpa using congrFun he (Fin.append (fun _ => false) y)

theorem adjust_oddBit (δ : BitString m → Fin k → K) (a x : BitString (k*m+m)) :
    oddBit b r k (shift (adjust b δ a) x) =
      (oddBit b r k (shift a x) ^^
        coord b r (oddEvaluate (δ (argumentWord k m a)) (encode b (argumentWord k m (shift a x))))) := by
  have hy : argumentWord k m (shift (adjust b δ a) x) = argumentWord k m (shift a x) := by
    rw [argumentWord_shift,argumentWord_adjust,argumentWord_shift]
  have hz : coefficients b k (shift (adjust b δ a) x) =
      fun i => coefficients b k (shift a x) i + δ (argumentWord k m a) i := by
    rw [coefficients_shift, coefficients_adjust, coefficients_shift]
    funext i
    exact (add_assoc _ _ _).symm
  rw [oddBit,hy,hz,oddEvaluate_add,coord_add]
  rfl

/-- The same involution matches all the outputs, even if a sample point
is used multiple times. This proof also keeps the address word fixed. -/
theorem exists_odd_sample_match (f g : BooleanFunction m)
    (h0 : f (fun _ => false) = g (fun _ => false))
    (hk : ℓ ≤ 2*k) (xs : Fin ℓ → BitString (k*m+m)) :
    ∃ e : Equiv.Perm (BitString (k*m+m)), Function.Involutive e ∧
      (∀ a, argumentWord k m (e a) = argumentWord k m a) ∧
      ∀ a i, oddMasked b r k f (shift a (xs i)) =
        oddMasked b r k g (shift (e a) (xs i)) := by
  let ys (v : BitString m) (i : Fin ℓ) := shift v (argumentWord k m (xs i))
  let target (y : K) := f ((encode b).symm y) ^^ g ((encode b).symm y)
  have ht : target 0 = false := by
    have h : (encode b).symm 0 = fun _ => false := (encode b).symm_apply_eq.mpr (encode_zero b).symm
    simp [target,h,h0]
  choose δ hδ using fun v => exists_oddEvaluate_eq b r (fun i => encode b (ys v i)) hk target ht
  refine ⟨(adjust_involutive b δ).toPerm _, adjust_involutive b δ,
    argumentWord_adjust b δ, fun a i => ?_⟩
  change _ = oddMasked b r k g (shift (adjust b δ a) (xs i))
  let y := argumentWord k m (shift a (xs i))
  have he : coord b r (oddEvaluate (δ (argumentWord k m a)) (encode b y)) = target (encode b y) :=
    hδ (argumentWord k m a) i
  have hy : argumentWord k m (shift (adjust b δ a) (xs i)) = y := by
    rw [argumentWord_shift,argumentWord_adjust]
    rfl
  rw [oddMasked,oddMasked,adjust_oddBit,hy,he]
  simp only [target,Equiv.symm_apply_apply,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  rfl

theorem odd_sample_agreement (k : ℕ) (f g : BooleanFunction m)
    (h0 : f (fun _ => false) = g (fun _ => false)) :
    SampleAgreement (oddMasked b r k f) (oddMasked b r k g) (2*k) := by
  intro ℓ hl xs
  obtain ⟨e,hi,_,he⟩ := exists_odd_sample_match b r f g h0 hl xs
  exact ⟨e,hi,he⟩

theorem moment_translate (f : BooleanFunction n) (v : BitString n)
    (xs : Fin ℓ → BitString n) : moment (f ∘ shift v) xs = moment f xs := by
  have hi : Function.Involutive (shift v) := by
    intro a
    funext i
    simp [shift]
  apply Fintype.sum_equiv (hi.toPerm _)
  intro a
  apply prod_congr rfl
  intro i _
  change sign (f (shift v (shift a (xs i)))) = sign (f (shift (shift v a) (xs i)))
  congr 2
  funext j
  simp [shift]

theorem moment_complement_even (f : BooleanFunction n) (c : Bool)
    (xs : Fin (2*k) → BitString n) :
    moment (fun x => f x ^^ c) xs = moment f xs := by
  have he (a : Bool) : sign (a ^^ c) = sign a * sign c := by
    cases a <;> cases c <;> simp [sign]
  have hs : sign c ^ 2 = 1 := by cases c <;> simp [sign]
  simp [moment,he,prod_mul_distrib,pow_mul,hs]

theorem odd_even_moment (f : BooleanFunction m) (xs : Fin (2*k) → BitString (k*m+m)) :
    moment (oddMasked b r k f) xs = moment (oddBit b r k) xs := by
  let c := f (fun _ => false)
  have ha := odd_sample_agreement b r k (fun y => f y ^^ c) (fun _ => false)
    (by simp [c])
  have h := ha.agreement _ le_rfl xs
  rw [oddMasked_false] at h
  rw [← h, ← moment_complement_even (oddMasked b r k f) c]
  apply congrArg (fun u => moment u xs)
  funext x
  exact Bool.xor_assoc _ _ _

end QGCT.Masking
