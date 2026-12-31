module

public import Cslib.Foundations.Data.BitString

/-!
# Finite Boolean observations of a balanced hidden bit

A visible set determines the bit exactly. For any hidden
set, a permutation of the finite source flips the bit while
preserving the observations at all its coordinates.
-/

@[expose] public section

namespace QGCT.Secret

open Cslib

structure Scheme {α : Type*} (M : Set α → Prop) (n j : ℕ) where
  secret : BitString n → Bool
  reveal : α → BitString n → BitString j
  balance : ∃ e : Equiv.Perm (BitString n), ∀ x, secret (e x) = !(secret x)
  hidden : ∀ S, ¬ M S → ∃ e : Equiv.Perm (BitString n), ∀ x,
    secret (e x) = !(secret x) ∧ ∀ i ∈ S, reveal i (e x) = reveal i x
  visible : ∀ S, M S → ∀ x y, (∀ i ∈ S, reveal i x = reveal i y) → secret x = secret y

end QGCT.Secret
