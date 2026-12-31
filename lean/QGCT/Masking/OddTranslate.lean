module

public import QGCT.Masking.OddSamples

/-!
# Translating the address supplies an independent factor

For a positive coefficient count the zero address is the only point
where changing the coefficients cannot affect the output. This detects
the address translation, after which setting all coefficients to zero
recovers the entire original mask.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

variable {m k : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : BinaryBasis m K) (r : Fin m)

def translatedOdd (k : ℕ) (u : BitString m × BooleanFunction m) :
    BooleanFunction (k*m+m) :=
  oddMasked b r k u.2 ∘ shift (pack (fun _ => fun _ => false) u.1)

theorem translatedOdd_at (v : BitString m) (f : BooleanFunction m)
    (z : Fin k → K) (y : BitString m) :
    translatedOdd b r k (v,f) (pack (fun j => (encode b).symm (z j)) y) =
      (coord b r (oddEvaluate z (encode b (shift v y))) ^^ f (shift v y)) := by
  simp [translatedOdd,oddMasked,oddBit,coefficients_shift,argumentWord_shift,coefficients]

omit [Algebra (ZMod 2) K] in
theorem oddEvaluate_first (hk : 0 < k) (a y : K) :
    oddEvaluate (Pi.single (⟨0,hk⟩ : Fin k) a) y = a * y := by
  simp [oddEvaluate,Pi.single_apply,ite_mul]

theorem translatedOdd_injective (hk : 0 < k) : Function.Injective (translatedOdd b r k) := by
  rintro ⟨v,f⟩ ⟨w,g⟩ h
  have he (z : Fin k → K) (y : BitString m) :
      (coord b r (oddEvaluate z (encode b (shift v y))) ^^ f (shift v y)) =
      (coord b r (oddEvaluate z (encode b (shift w y))) ^^ g (shift w y)) := by
    rw [← translatedOdd_at, ← translatedOdd_at,h]
  have hz (y : BitString m) : f (shift v y) = g (shift w y) := by
    simpa using he (fun _ => 0) y
  have hvw : v = w := by
    by_contra hn
    have hne : encode b (shift w v) ≠ 0 := by
      intro hx
      have hh := (encode b).injective (hx.trans (encode_zero b).symm)
      apply hn
      funext i
      simpa [shift] using congrFun hh i
    have hv : shift v v = fun _ => false := by funext; simp [shift]
    let a := b r / encode b (shift w v)
    have hh := he (Pi.single (⟨0,hk⟩ : Fin k) a) v
    rw [hz, oddEvaluate_first, oddEvaluate_first,hv,encode_zero,mul_zero,coord_zero,
      show a * encode b (shift w v) = b r from div_mul_cancel₀ _ hne,
      show coord b r (b r) = true from coord_setCoord b r true] at hh
    cases hh' : g (shift w v) <;> simp [hh'] at hh
  subst w
  have hfg : f = g := by
    funext x
    have hh : shift v (shift v x) = x := by funext; simp [shift]
    simpa only [hh] using hz (shift v x)
  rw [hfg]

/-- The free choices after fixing the value at zero. -/
abbrev FreeMask (m : ℕ) := {y : BitString m // y ≠ (fun _ => false)} → Bool

def anchored (f : FreeMask m) (y : BitString m) : Bool :=
  if h : y = (fun _ => false) then false else f ⟨y,h⟩

@[simp] theorem anchored_zero (f : FreeMask m) : anchored f (fun _ => false) = false := by
  simp [anchored]

theorem anchored_injective : Function.Injective (@anchored m) := by
  intro f g h
  funext y
  simpa [anchored,y.property] using congrFun h y.val

theorem card_freeMask (m : ℕ) : Nat.card (FreeMask m) = 2^(2^m-1) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_subtype_compl (fun y : BitString m => y = fun _ => false)]
  simp [BitString]

def anchoredTranslate (k : ℕ) (u : BitString m × FreeMask m) : BooleanFunction (k*m+m) :=
  translatedOdd b r k (u.1,anchored u.2)

theorem anchoredTranslate_injective (hk : 0 < k) :
    Function.Injective (anchoredTranslate b r k) := by
  intro x y h
  obtain ⟨h1,h2⟩ := Prod.mk.inj (translatedOdd_injective b r hk h)
  exact Prod.ext h1 (anchored_injective h2)

theorem anchoredTranslate_agreement (k : ℕ) (u : BitString m × FreeMask m) :
    Agreement (anchoredTranslate b r k u) (oddBit b r k) (2*k) := by
  have ha := odd_sample_agreement b r k (anchored u.2) (fun _ => false) (anchored_zero _)
  rw [oddMasked_false] at ha
  intro ℓ hℓ xs
  rw [anchoredTranslate,translatedOdd,moment_translate]
  exact ha.agreement ℓ hℓ xs

end QGCT.Masking
