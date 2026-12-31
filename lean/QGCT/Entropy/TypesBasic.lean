module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The common permutation source for empirical type classes

Replicate every point of a uniform source `k` times and permute all
positions. Each reading gives a word with a fixed histogram. A joint
reading gives the pointwise tuple of the individual words, on exactly
the same source. All logarithms in the entropy definition are binary.
-/

@[expose] public section

noncomputable section

namespace QGCT.Entropy.Types

open scoped Classical BigOperators
open Finset

variable {Ω β : Type*}

/-- One and the same finite source for every reading. -/
abbrev Source (Ω : Type*) (k : ℕ) := Equiv.Perm (Ω × Fin k)

/-- Read every position after the permutation has been applied. -/
def word (k : ℕ) (X : Ω → β) (σ : Source Ω k) (a : Ω × Fin k) := X (σ a).1

/-- Shannon entropy in bits of a list of masses. -/
def shannon [Fintype β] (p : β → ℝ) := -∑ y, p y * Real.logb 2 (p y)

variable [Fintype Ω] [DecidableEq β]

def count (X : Ω → β) (y : β) : ℕ := Fintype.card {x // X x = y}

def mass (X : Ω → β) (y : β) : ℝ := (count X y : ℝ) / Fintype.card Ω

/-- Entropy of an arbitrary finite-valued reading of a finite uniform source. -/
def entropy [Fintype β] (X : Ω → β) : ℝ := shannon (mass X)

theorem sum_count [Fintype β] (X : Ω → β) : ∑ y, count X y = Fintype.card Ω := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv X)
  rw [Fintype.card_sigma] at h
  exact h

theorem sum_mass [Nonempty Ω] [Fintype β] (X : Ω → β) : ∑ y, mass X y = 1 := by
  unfold mass
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_count, div_self]
  exact_mod_cast Fintype.card_ne_zero

end QGCT.Entropy.Types
