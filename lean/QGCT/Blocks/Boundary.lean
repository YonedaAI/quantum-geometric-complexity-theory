module

public import QGCT.Blocks.Dimension
public import QGCT.Blocks.Levels

/-!
# A one-dimensional deficit detects a missing comparison level
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion Module

namespace QGCT.Blocks

def dimensionAt (s : Bool) (i L : ℕ) := size (clocks (reading s i)) L

variable (s : Bool) {i : ℕ} {A : Set Word} (hi : Decides i A)
include hi

theorem representatives {d : ℕ} (h : d ∉ band s i) (j : ℕ) :
    ∃ a : Fin (d+1), reading s i j = reading s i a := by
  rcases le_total j d with hj|hj
  · exact ⟨⟨j,by omega⟩,rfl⟩
  exact ⟨⟨d,by omega⟩,stationary s hi h j hj⟩

theorem saturates {d : ℕ} (h : d ∉ band s i) (h' : ∀ j < d, j ∈ band s i) (L : ℕ) :
    dimensionAt s i L = min (2*L+1) (4*(d+1)) :=
  dimension (small_reading s i) (fun a : Fin (d+1) => a.val)
    (distinct s (i := i) (fun j hj => h' j (by omega))) (representatives s hi h) L

theorem early {d : ℕ} (h : d ∈ band s i) {L : ℕ} (hl : L < 2*(d+2)) :
    dimensionAt s i L = 2*L+1 :=
  maximal (small_reading s i) (fun a : Fin (d+2) => a.val)
    (distinct s (i := i) (fun _ hj => hi.initial h (by omega))) (by omega)

theorem late {d : ℕ} (h : d ∉ band s i) (L : ℕ) :
    dimensionAt s i L ≤ 4*(d+1) := by
  rw [dimensionAt,size,clock_reduction (small_reading s i)]
  exact limited (f := fun a : Fin (d+1) => a.val) (representatives s hi h) _

theorem exact_test (d : ℕ) :
    dimensionAt s i (2*(d+1)) = 4*(d+1)+1 ↔ d ∈ band s i := by
  constructor
  · intro he
    by_contra hn
    exact (Nat.lt_succ_self _).not_ge (he.symm.trans_le (late s hi hn _))
  intro h
  rw [early s hi h (by omega)]
  omega

def Grows (s : Bool) (i : ℕ) := ∀ L, dimensionAt s i L = 2*L+1

theorem growth_iff : Grows s i ↔ ¬Easy s A := by
  rw [hi.unbounded_iff]
  constructor
  · intro h d
    apply (exact_test s hi d).mp
    rw [h]
    omega
  exact fun h L => early s hi (h L) (by omega)

theorem stops (he : Easy s A) :
    ∃ d : ℕ, d ∉ band s i ∧ (∀ j < d, j ∈ band s i) ∧
      ∀ L, dimensionAt s i L = min (2*L+1) (4*(d+1)) := by
  obtain ⟨d,h₁,h₂⟩ := break_point s hi he
  exact ⟨d,h₂,h₁,saturates s hi h₂ h₁⟩

end QGCT.Blocks
