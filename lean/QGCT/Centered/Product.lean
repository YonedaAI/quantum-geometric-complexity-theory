module

public import QGCT.Centered.Lower

/-!
# The product reads a coordinate of maximal period
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Matrix QGCT.Transport QGCT.GeometricComplexity
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
variable {I J T : Type*} {F G : I → J}

def together (T : Type*) (e : Equiv.Perm I) : Equiv.Perm (T → I) where
  toFun x := fun t => e (x t)
  invFun x := fun t => e.symm (x t)
  left_inv x := by funext i; exact e.symm_apply_apply _
  right_inv x := by funext i; exact e.apply_symm_apply _

theorem together_pow (e : Equiv.Perm I) (n : ℕ) (x : T → I) (t : T) :
    ((together T e)^n) x t = (e^n) (x t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ' e,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    exact congrArg e ih

namespace Clock

variable {t : ℕ} (c : Clock t F G)

lemma double (i : I) : (c.move^(2*t)) i = i := (c.exact_period i (2*t)).mpr (c.division i).2

variable [Nonempty T]

def pick (p : T → Prop) : T :=
  if h : ∃ t, p t then Classical.choose h else Classical.arbitrary T

lemma picks {p : T → Prop} (h : ∃ t, p t) : p (pick p) := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec h

def focus (b : T → J) : T := pick (c.long ∘ b)

theorem same_focus (x : T → I) : c.focus (F ∘ x) = c.focus (G ∘ x) := by
  unfold focus
  apply congrArg pick
  exact funext fun i => propext (c.constant (x i))

def product (T : Type*) [Nonempty T] :
    Clock t (fun x : T → I => F ∘ x) (fun x : T → I => G ∘ x) where
  pos := c.pos
  move := together T c.move
  link x := funext fun i => c.link (x i)
  long b := ∃ i, c.long (b i)
  constant x := exists_congr fun i => c.constant (x i)
  height b := c.height (b (c.focus b))
  high x hx := by
    have h : c.long (F (x (c.focus (F ∘ x)))) :=
      picks (p:=c.long ∘ (F ∘ x)) hx
    obtain ⟨hi,hg,_⟩ := c.high _ h
    refine ⟨hi,?_,?_⟩
    · rw [← c.same_focus x]
      exact hg
    · funext i
      rw [together_pow,c.double]
  low x hx := by
    have h (i : T) : ¬ c.long (F (x i)) := fun ht => hx ⟨i,ht⟩
    obtain ⟨hi,hg,_⟩ := c.low _ (h (c.focus (F ∘ x)))
    refine ⟨hi,?_,?_⟩
    · rw [← c.same_focus x]
      exact hg
    · funext i
      rw [together_pow]
      exact (c.low _ (h i)).2.2

end Clock
end QGCT.Centered
