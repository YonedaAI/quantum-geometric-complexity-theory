module

public import QGCT.Cycles.SatMarginal

/-!
# Adaptive interpolation for signed weights on SAT's support envelope

Deleting a coordinate leaves the union of the two possible suffix sets.
After the projected weight is zero, either slice is supported on the
intersection. Seven possible support conditions suffice throughout.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Frame

inductive Condition where
  | initial
  | afterFirst
  | between
  | possible
  | allStates
  | midOrAll
  | empty
  deriving DecidableEq, Fintype

open Condition

def allowed : Condition → Context → Bool
  | initial => start
  | afterFirst => waiting
  | between => ready
  | possible => fun z => z != Context.dead
  | allStates => fun z => z == Context.any
  | midOrAll => fun z => z == Context.continuing || z == Context.any
  | empty => fun _ => false

def project : Condition → Condition
  | initial => afterFirst
  | afterFirst | midOrAll => between
  | between | possible => possible
  | allStates => midOrAll
  | empty => empty

def common : Condition → Condition
  | initial | allStates | empty => empty
  | afterFirst | possible => between
  | between | midOrAll => allStates

def credit : Condition → ℕ
  | initial | between | midOrAll => 1
  | afterFirst | possible => 2
  | allStates | empty => 0

theorem allowed_project : ∀ c z, allowed (project c) z =
    (allowed c (add true z) || allowed c (add false z)) := by decide

theorem allowed_common : ∀ c z, allowed (common c) z =
    (allowed c (add true z) && allowed c (add false z)) := by decide

theorem project_step : ∀ c, credit (project c) ≤ credit c + 1 := by decide

theorem common_step : ∀ c, common c ≠ empty → credit (common c) + 1 ≤ credit c := by
  decide

def supports (c : Condition) (a : BitString n → ℤ) :=
  ∀ x, a x ≠ 0 → allowed c (status x) = true

theorem project_support {a : BitString (n+1) → ℤ} {c : Condition} (h : supports c a) :
    supports (project c) (projection a) := by
  intro x hx
  rw [allowed_project,Bool.or_eq_true,← status_prepend,← status_prepend]
  by_cases ht : a (cons true x) = 0
  · exact Or.inr (h _ (fun hf => hx (by simp [projection,ht,hf])))
  exact Or.inl (h _ ht)

theorem common_support {a : BitString (n+1) → ℤ} {c : Condition} (h : supports c a)
    (hz : ∀ x, projection a x = 0) : supports (common c) (slice a) := by
  intro x hx
  rw [allowed_common,Bool.and_eq_true,← status_prepend,← status_prepend]
  refine ⟨h _ hx, h _ ?_⟩
  intro hf
  exact hx (by simpa [projection,hf,slice] using hz x)

theorem interpolate {c : Condition} (a : BitString n → ℤ) (ha : supports c a)
    (hv : vanishes a ((n+credit c)/2)) : ∀ x, a x = 0 := by
  induction n generalizing c with
  | zero =>
    intro x
    exact (marginal_nil a x).symm.trans (hv ∅ (by simp) x)
  | succ n ih =>
    have hz : ∀ x, projection a x = 0 :=
      ih _ (project_support ha) (vanishes_mono (vanish_projection hv)
        (by have := project_step c; omega))
    have hc := common_support ha hz
    have ht : ∀ x, slice a x = 0 := by
      by_cases he : common c = empty
      · rw [he] at hc
        intro x
        by_contra hn
        exact Bool.false_ne_true (hc x hn)
      apply ih _ hc
      exact vanish_slice (vanishes_mono hv (by have := common_step c he; omega))
    intro x
    rw [← eta x]
    cases x 0
    · have hf := hz (tail x)
      unfold slice at ht
      rwa [projection,ht,zero_add] at hf
    exact ht _

end Frame

end PrefixGeometry

end QGCT.Cycles
