module

public import QGCT.Cycles.SatBasis

/-!
# An injective scalar interpolation map on the parser support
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

open Condition

def oneMask (x : BitString n) (a : BitString n → ℤ) :=
  marginal a (mask x) (fun _ => true)

def invisible (c : Condition) (a : BitString n → ℤ) :=
  ∀ x, usable c x → oneMask x a = 0

theorem one_prepend :
    cons true (fun _ : Fin n => true) = (fun _ : Fin (n+1) => true) :=
  eta (fun _ : Fin (n+1) => true)

theorem one_project (a : BitString (n+1) → ℤ) (x : BitString n) :
    oneMask x (projection a) = oneMask (cons false x) a := by
  rw [oneMask,oneMask,project_marginal,mask_cons_false,one_prepend]

theorem one_slice (a : BitString (n+1) → ℤ) (x : BitString n) :
    oneMask x (slice a) = oneMask (cons true x) a := by
  rw [oneMask,oneMask,slice_marginal,mask_cons_true,one_prepend]

theorem complete {c : Condition} (a : BitString n → ℤ) (hs : supports c a)
    (hv : invisible c a) : ∀ x, a x = 0 := by
  induction n generalizing c with
  | zero =>
    intro x
    by_contra hn
    have hu : usable c x := by
      have := hs x hn
      simp only [status,List.ofFn_zero,parse] at this
      simpa only [usable,List.ofFn_zero,selects] using this
    have h := hv x hu
    rw [oneMask,show mask x = ∅ by ext i; exact Fin.elim0 i,marginal_nil] at h
    exact hn ((congrArg a (Subsingleton.elim _ _)).trans h)
  | succ n ih =>
    have hz : ∀ x, projection a x = 0 := by
      apply ih _ (project_support hs)
      intro x hx
      rw [one_project]
      exact hv _ ((usable_step ..).mpr hx)
    have ht : ∀ x, slice a x = 0 := by
      apply ih _ (common_support hs hz)
      intro x hx
      rw [one_slice]
      exact hv _ ((usable_step ..).mpr hx)
    intro x
    rw [← eta x]
    cases x 0
    · have hf := hz (tail x)
      unfold slice at ht
      rwa [projection,ht,zero_add] at hf
    exact ht _

theorem injective_basis {c : Condition} {a b : BitString n → ℤ} (ha : supports c a)
    (hb : supports c b) (h : ∀ x, usable c x → oneMask x a = oneMask x b) : a = b := by
  have hs : supports c (a - b) := by
    intro x hx
    by_cases he : a x = 0
    · exact hb _ (fun hf => hx (by simp [he,hf]))
    exact ha _ he
  apply sub_eq_zero.mp
  apply funext
  apply complete _ hs
  intro x hx
  rw [oneMask,marginal_sub]
  exact sub_eq_zero.mpr (h x hx)

end Frame

end PrefixGeometry

end QGCT.Cycles
