module

public import QGCT.Gap.MycDual

/-!
# An exponential reduced numerator in linear arity

Start at a single edge. A step sends (a,b) to (a²+b²,ab)
and v vertices to 2v+1 vertices. The representation needs exactly
one support coordinate per vertex at every step.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

namespace Myc

variable {V I : Type} {G : V → V → Prop} {a b N : ℕ}

theorem coprime (h : Nat.Coprime a b) : Nat.Coprime (a*a+b*b) (a*b) := by
  apply Nat.Coprime.mul_right
  · rw [add_comm,Nat.coprime_add_mul_left_left]
    exact h.symm.mul_left h.symm
  rw [Nat.coprime_add_mul_left_left]
  exact h.mul_left h

def ratio [Fintype V] (R : Ratio G a b) : Ratio (edge G) (a*a+b*b) (a*b) where
  positive := Nat.mul_pos (R.positive.trans_le R.order) R.positive
  order := (Nat.mul_le_mul_left a R.order).trans (Nat.le_add_right _ _)
  reduced := coprime R.reduced
  color := primal R.order R.color
  w := weights R
  total := weights_total R
  stable := weights_stable R

def pair : Model (fun a b : Bool => a ≠ b) Bool where
  support v := {v}
  inhabited v := ⟨v,rfl⟩
  conflict u v := by simp

def pairRatio : Ratio (fun a b : Bool => a ≠ b) 2 1 where
  positive := by decide
  order := by decide
  reduced := by decide
  color := by
    refine ⟨{{false}}+{{true}},by simp,?_,?_⟩
    · rw [valid_add,valid_single,valid_single]
      simp [Stable]
    intro v
    rw [mass_add,mass_single,mass_single]
    cases v <;> simp [present]
  w _ := 1
  total := by simp
  stable A h := by
    have hh : false ∈ A → true ∈ A → False := fun hl hr =>
      h _ hl _ hr Bool.false_ne_true
    rw [weight,Fintype.sum_bool]
    by_cases hl : false ∈ A <;> by_cases hr : true ∈ A <;> simp [present,hl,hr] at hh ⊢

structure Stage (t : ℕ) where
  V : Type
  [finite : Fintype V]
  G : V → V → Prop
  edge_exists : ∃ u v, G u v
  size : Fintype.card V + 1 = 3*2^t
  M : Model G V
  covered : M.Covered
  a : ℕ
  b : ℕ
  R : Ratio G a b
  large : 2^(2^t) ≤ a

attribute [local instance] Stage.finite

def start : Stage 0 where
  V := Bool
  G := fun a b => a ≠ b
  edge_exists := ⟨false,true,Bool.false_ne_true⟩
  size := by simp
  M := pair
  covered i := ⟨i,rfl⟩
  a := 2
  b := 1
  R := pairRatio
  large := by decide

def step {t : ℕ} (s : Stage t) : Stage (t+1) := by
  have : Nonempty s.V := s.edge_exists.nonempty
  exact {
    V := Next s.V
    G := edge s.G
    edge_exists := by
      obtain ⟨u,v,h⟩ := s.edge_exists
      exact ⟨old u,old v,h⟩
    size := by
      change Fintype.card (Option (s.V ⊕ s.V))+1 = _
      rw [Fintype.card_option,Fintype.card_sum,pow_succ]
      have := s.size
      omega
    M := model s.M
    covered := covered s.M s.covered
    a := s.a*s.a+s.b*s.b
    b := s.a*s.b
    R := ratio s.R
    large := by
      rw [pow_succ,show 2^t*2 = 2^t+2^t by omega,pow_add]
      exact (Nat.mul_le_mul s.large s.large).trans (Nat.le_add_right _ _)
  }

def stage : (t : ℕ) → Stage t
  | 0 => start
  | t+1 => step (stage t)

end Myc

end QGCT.Gap.Slices.Colors
