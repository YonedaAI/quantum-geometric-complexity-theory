module

public import QGCT.Restrictions.Observations

/-!
# Balanced tests for two distinct latent variables
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

abbrev Atom (r : ℕ) := Axis r × Bool
abbrev Signed (r : ℕ) := Fin r × Bool
def literal (g : Atom r) : BooleanFunction r := fun z => readAxis g.1 z ^^ g.2
def coord (u : Signed r) : BooleanFunction r := literal (some u.1,u.2)

theorem balanced_of_flip (g : BooleanFunction r) (b : BitString r)
    (h : ∀ z, g (shift b z) = !g z) : balanced g := by
  let f := fun z => sign (g z)
  have hh := Equiv.sum_comp (translate b) f
  simp only [f,translate_apply,h,sign_flip,sum_neg_distrib] at hh
  unfold balanced
  rw [cube_mean,show ∑ z, sign (g z) = 0 by linarith,zero_div]

theorem coord_balanced (u : Signed r) : balanced (coord u) := by
  refine balanced_of_flip _ (fun j => decide (j = u.1)) fun z => ?_
  simp [coord,literal,readAxis,shift]

theorem two_balanced {u v : Signed r} (h : u.1 ≠ v.1) : balanced (plus (coord u) (coord v)) := by
  refine balanced_of_flip _ (fun j => decide (j = u.1)) fun z => ?_
  simp [coord,literal,readAxis,shift,plus,Ne.symm h]

def ordinary (a : Sample n r k) (f : BooleanFunction n) := ∃ g : Atom r, fits a f (literal g)

theorem ordinary_const (a : Sample n r k) (c : Bool) : ordinary a (fun _ => c) := by
  exact ⟨(none,c),fun _ => by simp [agrees,literal,readAxis]⟩

theorem ordinary_inputs (a : Sample n r k) {f : BooleanFunction n} (h : f ∈ inputs n) :
    ordinary a f := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨(a.1.1 j,a.1.2 j),fun _ => rfl⟩

theorem ordinary_unary (a : Sample n r k) (f : BooleanFunction n) (u : Axis r)
    (b : Bool → Bool) (h : ∀ j, f (X a.1 (a.2 j)) = b (readAxis u (a.2 j))) :
    ordinary a f := by
  by_cases he : b false = b true
  · refine ⟨(none,b false),fun j => ?_⟩
    rw [agrees,h]
    cases hb : readAxis u (a.2 j) <;> simp [literal,readAxis,he]
  refine ⟨(u,b false),fun j => ?_⟩
  rw [agrees,h]
  change b (readAxis u (a.2 j)) = (readAxis u (a.2 j) ^^ b false)
  cases readAxis u (a.2 j)
  · simp
  cases h₁ : b true <;> cases h₂ : b false <;> simp_all

end QGCT.Restrictions
