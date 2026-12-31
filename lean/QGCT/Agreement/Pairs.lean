module

public import QGCT.Masking.QueryInterpolationParity

/-!
# Quadratic features distinguish unordered pairs of distinct words
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*}

/-- The XOR differences distinguish all unordered pairs. The diagonal
is a single separate class. -/
structure PairCode (e : I → BitString n) : Prop where
  inj : Function.Injective e
  distinct : ∀ x y i j, x ≠ y → shift (e x) (e y) = shift (e i) (e j) →
    (x = i ∧ y = j) ∨ (x = j ∧ y = i)

def features (x : BitString d) : BitString (d*d) :=
  fun k => x (finProdFinEquiv.symm k).1 && x (finProdFinEquiv.symm k).2

@[simp] theorem feature (x : BitString d) (i j : Fin d) :
    features x (finProdFinEquiv (i,j)) = (x i && x j) := by simp [features]

theorem feature_inj : Function.Injective (features (d := d)) := by
  intro x y h
  funext i
  simpa using congrFun h (finProdFinEquiv (i,i))

theorem recover (x y u v : BitString d)
    (h : shift (features x) (features y) = shift (features u) (features v))
    {i : Fin d} (hd : x i ≠ y i) (ha : x i = u i) : x = u ∧ y = v := by
  have one (j : Fin d) : (y j ^^ x j) = (v j ^^ u j) := by
    simpa [shift] using congrFun h (finProdFinEquiv (j,j))
  have two (j : Fin d) : ((y i && y j) ^^ (x i && x j)) =
      ((v i && v j) ^^ (u i && u j)) := by
    simpa [shift] using congrFun h (finProdFinEquiv (i,j))
  have bit : ∀ x y u v a b c e : Bool, x ≠ y → x = u →
      (y ^^ x) = (v ^^ u) → (b ^^ a) = (e ^^ c) →
      ((y && b) ^^ (x && a)) = ((v && e) ^^ (u && c)) → a = c ∧ b = e := by decide
  have aux (j : Fin d) := bit _ _ _ _ _ _ _ _ hd ha (one i) (one j) (two j)
  exact ⟨funext fun j => (aux j).1,funext fun j => (aux j).2⟩

theorem feature_code (d : ℕ) : PairCode (features (d := d)) where
  inj := feature_inj
  distinct := by
    intro x y u v hxy he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    by_cases hu : x i = u i
    · exact Or.inl (recover x y u v he hi hu)
    have hv : x i = v i := by
      have h : (y i ^^ x i) = (v i ^^ u i) := by
        simpa [shift] using congrFun he (finProdFinEquiv (i,i))
      exact (show ∀ x y u v : Bool, x ≠ y → x ≠ u → (y ^^ x) = (v ^^ u) → x = v
        from by decide) _ _ _ _ hi hu h
    have ht : shift (features u) (features v) = shift (features v) (features u) :=
      funext fun _ => Bool.xor_comm _ _
    exact Or.inr (recover x y v u (he.trans ht) hi hv)

theorem PairCode.comp {J : Type*} {e : I → BitString n} (he : PairCode e)
    {u : J → I} (hu : Function.Injective u) : PairCode (e ∘ u) where
  inj := he.inj.comp hu
  distinct := by
    intro x y i j hxy h
    rcases he.distinct _ _ _ _ (hu.ne hxy) h with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨hu a,hu b⟩
    exact Or.inr ⟨hu a,hu b⟩
end QGCT.Agreement
