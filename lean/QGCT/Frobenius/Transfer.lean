module

public import QGCT.Frobenius.Orbit
public import QGCT.Rates.Transfer

/-!
# Transfer from the low-energy band to finite Galois characters

For each level all comparisons are exact. Dimensions of the arithmetic
realizations and the address cutoff are not required to be polynomial.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison QGCT.Periodic
open QGCT.Langlands.Arithmetic QGCT.TensorPricing QGCT.GeometricComplexity.Orbit

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open QGCT.Uniform

namespace QGCT.Frobenius


variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {s : Bool} {i M d : ℕ} {A : Set Word}

theorem character_iff :
    Detects (board s i M d k p) ↔ Comparison.minor s i d (cut M) ≠ 0 := by
  rw [detects_iff (board_sharp _ _ _ _ _ _)]
  have hh : (table (sample s i) M (d+1)).det ≠ 0 ↔ Comparison.minor s i d (cut M) ≠ 0 := by
    rw [table,← RingHom.map_det]
    exact Complex.ofReal_ne_zero
  rw [← hh]
  constructor
  · intro he
    exact (data s i).visible_det (le_min_iff.mp (le_of_eq he.symm)).2
  intro he
  rw [width,capacity,← (data s i).rank_eq,rank_of_det_ne_zero he,Fintype.card_fin]

theorem witnessed (hi : Decides i A) :
    d ∈ band s i ↔ ∃ M, Detects (board s i M d k p) := by
  simp_rw [character_iff k p]
  constructor
  · intro hd
    obtain ⟨m,hm⟩ := (hi.open_level hd).2.exists
    exact ⟨m,hm.ne'⟩
  rintro ⟨m,hm⟩
  by_contra hn
  exact hm (hi.closed_level hn ((data _ _).truncate m))

theorem stable (hi : Decides i A) :
    d ∈ band s i ↔ ∀ᶠ M in atTop, Detects (board s i M d k p) := by
  refine ⟨fun hd => ?_,fun h => (witnessed k p hi).mpr h.exists⟩
  filter_upwards [(hi.open_level hd).2] with m hm
  exact (character_iff _ _).2 hm.ne'

theorem structural (D : Description) (hi : Decides i D.language) (s : Bool) (d : ℕ) :
    (frequency d ∈ Shift.lowBand D s ↔ 0 < (observed s i d).det) ∧
    (0 < (observed s i d).det ↔ ∃ M, Detects (board s i M d k p)) ∧
    (frequency d ∈ Shift.lowBand D s ↔ ∀ᶠ M in atTop, Detects (board s i M d k p)) := by
  have he := bridge D hi s d
  refine ⟨he,he.symm.trans ?_,?_⟩
  · rw [Shift.identification D s hi,in_grid,witnessed k p hi]
  rw [Shift.identification D s hi,in_grid,stable k p hi]

end QGCT.Frobenius
