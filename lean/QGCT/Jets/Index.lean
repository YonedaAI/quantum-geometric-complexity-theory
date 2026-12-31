module

public import QGCT.Jets.Recurrence
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Polynomial relations with the time index as an extra variable

A finite shift translates the time variable and renames all the
measurement variables. A periodic assignment sees only translation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

namespace Index

open Polynomial
abbrev Coef := MvPolynomial ℕ ℝ
abbrev Rule := Polynomial Coef

structure Action where
  jump : ℕ → ℕ → ℕ
  inj : ∀ b, Function.Injective (jump b)
  periodic : ∀ {v : ℕ → ℝ} {b : ℕ}, shifts v b = v → v ∘ jump b = v

def standard : Action where
  jump := fun b i => b+i
  inj _ _ _ h := Nat.add_left_cancel h
  periodic h := h

def Follows (a : Action) (x : ℕ → ℕ → ℝ) := ∀ n b, x n ∘ a.jump b = x (n+b)

theorem basic (u : ℕ → ℝ) : Follows standard (shifts u) := by
  intro n b
  funext i
  simp [shifts,standard,Nat.add_assoc]

def test (q : Rule) (x : ℕ → ℕ → ℝ) (n : ℕ) :=
  eval (n:ℝ) (q.map (MvPolynomial.eval (x n)))

def Relation (q : Rule) (x : ℕ → ℕ → ℝ) := ∀ᶠ n in atTop, test q x n = 0

def atTime (q : Rule) (u : ℕ → ℝ) (n : ℕ) :=
  eval (n:ℝ) (q.map (MvPolynomial.eval (shifts u n)))

def Holds (q : Rule) (u : ℕ → ℝ) := ∀ᶠ n in atTop, atTime q u n = 0

variable (a : Action)

def push (b : ℕ) : Coef →+* Coef := (MvPolynomial.rename (a.jump b)).toRingHom

def next (b : ℕ) (q : Rule) := taylor (b : Coef) (q.map (push a b))

theorem push_inj (b : ℕ) : Function.Injective (push a b) :=
  MvPolynomial.rename_injective _ (a.inj b)

theorem after (b : ℕ) (v : ℕ → ℝ) :
    (MvPolynomial.eval v).comp (push a b) = MvPolynomial.eval (v ∘ a.jump b) := by
  apply RingHom.ext
  exact fun f => MvPolynomial.eval_rename (a.jump b) v f

theorem move (q : Rule) (b : ℕ) (v : ℕ → ℝ) :
    (next a b q).map (MvPolynomial.eval v) =
      taylor (b:ℝ) (q.map (MvPolynomial.eval (v ∘ a.jump b))) := by
  rw [next,map_taylor,map_natCast,Polynomial.map_map,after]

theorem move_time (q : Rule) {x : ℕ → ℕ → ℝ} (hx : Follows a x) (b n : ℕ) :
    test (next a b q) x n = test q x (n+b) := by
  rw [test,test,move,taylor_eval,hx n b,Nat.cast_add]

theorem periodic {p : Coef} (hp : p ≠ 0) :
    ∃ b : ℕ, 0 < b ∧ ∃ v : ℕ → ℝ, shifts v b = v ∧ MvPolynomial.eval v p ≠ 0 := by
  have hn : ∃ x, MvPolynomial.eval x p ≠ 0 := by
    by_contra! hh
    exact hp (MvPolynomial.funext fun x => by rw [hh,map_zero])
  obtain ⟨x,hx⟩ := hn
  let b := p.vars.sup id + 1
  let v (i : ℕ) := x (i % b)
  refine ⟨b,Nat.succ_pos _,v,?_,?_⟩
  · funext i
    simp [shifts,v]
  have he : MvPolynomial.eval v p = MvPolynomial.eval x p := by
    apply MvPolynomial.hom_congr_vars _ _ rfl
    · ext
      simp
    · intro i hi _
      have hb : i < b := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      rw [MvPolynomial.eval_X,MvPolynomial.eval_X]
      exact congrArg x (Nat.mod_eq_of_lt hb)
  rwa [he]

theorem fixed {b : ℕ} (hb : 0 < b) {q : ℝ[X]} (he : taylor (b:ℝ) q = q) :
    q = C (eval 0 q) := by
  have hh (n : ℕ) : eval (n*(b:ℝ)) q = eval 0 q := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,← taylor_eval,he,ih]
  apply eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℕ => n * (b:ℝ)) := by
    intro x y h
    exact_mod_cast mul_right_cancel₀ (show (b:ℝ) ≠ 0 by positivity) h
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  exact (hh n).trans eval_C.symm

end Index
end QGCT.Jets
