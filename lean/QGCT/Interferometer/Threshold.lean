module

public import QGCT.Interferometer.Separate
public import QGCT.Rotor.Transfer
public import QGCT.Frobenius.Unified

/-!
# Sharp simultaneous threshold for memory and identifiability
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open QGCT.Tomography QGCT.Rotor

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Spectral QGCT.Frobenius

namespace QGCT.Interferometer

variable (s : Bool) (i : ℕ)

def phases : Word → Circle := point ∘ level s i
def record := signal (phases s i)

def names (v : ℕ) : Word :=
  if h : v ∈ band s i then Classical.choose h else []

theorem names_at {v : ℕ} (h : v ∈ band s i) :
    level s i (names s i v) = v := by
  rw [names,dite_eq_left h]
  exact Classical.choose_spec h

variable {s i} {A : Set Word} {d : ℕ}

theorem distinct_levels (hi : Decides i A) (h : d ∈ band s i) :
    Function.Injective (phases s i ∘ (fun j : Fin (d+1) => names s i j.val)) := by
  intro a b he
  have atLevel (j : Fin (d+1)) := names_at s i (v := j.val)
    (hi.initial h (Nat.le_of_lt_succ j.isLt))
  change point (level s i (names s i a.val)) = point (level s i (names s i b.val)) at he
  rw [atLevel a,atLevel b] at he
  apply Fin.ext
  apply Rotor.distinct
  rw [cosine,cosine,he]

theorem enough (hi : Decides i A) (h : d ∉ band s i) :
    Global (record s i) (2*d) := by
  apply compress (phases s i) (fun j : Fin d => names s i j.val)
  intro w
  have hw : level s i w ∈ band s i := ⟨w,rfl⟩
  have he : level s i w < d := lt_of_not_ge fun hg => h (hi.initial hw hg)
  exact ⟨⟨_,he⟩,congrArg point (names_at s i hw).symm⟩

theorem threshold (hi : Decides i A) (s : Bool) (d : ℕ) :
    Global (record s i) d ↔ d/2 ∉ band s i := by
  constructor
  · intro h hm
    have := lower h (distinct_levels hi hm)
    omega
  intro h
  exact ((selection (phases s i)).rigidity _).mpr
    ((((selection (phases s i)).rigidity _).mp (enough hi h)).mono (by omega))

theorem window (hi : Decides i A) (s : Bool) (N d : ℕ) :
    Possible (record s i) N d ↔ N < d ∨ d/2 ∉ band s i :=
  ((selection (phases s i)).compression N d).trans (or_congr Iff.rfl (threshold hi s d))

theorem known (hi : Decides i A) (s : Bool) (N : ℕ) :
    Determines (device (phases s i)) input N ↔ N/2 ∉ band s i :=
  ((selection (phases s i)).rigidity N).symm.trans (threshold hi s N)

end QGCT.Interferometer
