module

public import QGCT.Quantum.ParityDetect

/-!
# Each changed data bit changes both of its designated entries
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {f : BooleanFunction n} {T : Test f J}
    {i j : J} {a b : J → Bool} {S : Finset J}

def early (T : Test f J) (i : J) := min (T.left i) (T.right i)

def late (T : Test f J) (i : J) := max (T.left i) (T.right i)

lemma order (T : Test f J) (i : J) :
    early T i = T.left i ∧ late T i = T.right i ∨
    early T i = T.right i ∧ late T i = T.left i := by
  rcases le_total (T.left i) (T.right i) with h|h
  · exact Or.inl ⟨min_eq_left h,max_eq_right h⟩
  exact Or.inr ⟨min_eq_right h,max_eq_left h⟩

lemma early_inj (hp : Pulse.Paired T) (hr : Function.Injective T.right) :
    Function.Injective (early T) := by
  intro i j e
  rcases order T i with h|h <;> rcases order T j with h'|h' <;> rw [h.1,h'.1] at e
  · exact T.inj e
  · exact (hp.1 _ _ e).elim
  · exact (hp.1 _ _ e.symm).elim
  exact hr e

lemma both_change (hp : Pulse.Paired T) (hne : a i ≠ b i) :
    T.row a (T.left i) ≠ T.row b (T.left i) ∧ T.row a (T.right i) ≠ T.row b (T.right i) := by
  constructor
  · intro h
    have h₁ : mix {T.left i} (T.row a) (T.row b) = T.row b := by
      funext u;by_cases he : u = T.left i <;> simp [mix,he,h]
    have h₂ : mix {T.left i} (T.row b) (T.row a) = T.row a := by
      funext u;by_cases he : u = T.left i <;> simp [mix,he,h]
    have := T.crosses a b i hne {T.left i} (mem_singleton_self _) (by simp [Ne.symm (hp.1 i i)])
    simp [h₁,h₂,T.rejects] at this
  intro h
  let D := ({T.right i} : Finset (Fin n))ᶜ
  have h₁ : mix D (T.row a) (T.row b) = T.row a := by
    funext u;by_cases he : u = T.right i <;> simp [mix,D,he,h]
  have h₂ : mix D (T.row b) (T.row a) = T.row b := by
    funext u;by_cases he : u = T.right i <;> simp [mix,D,he,h]
  have := T.crosses a b i hne D (by simp [D,hp.1 i i]) (by simp [D])
  simp [h₁,h₂,T.rejects] at this

lemma early_change (hp : Pulse.Paired T) (hne : a i ≠ b i) :
    T.row a (early T i) ≠ T.row b (early T i) := by
  rcases order T i with h|h <;> rw [h.1]
  · exact (both_change hp hne).1
  exact (both_change hp hne).2

end QGCT.Quantum.Parity
