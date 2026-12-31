module

public import QGCT.Shift.Block
public import QGCT.Comparison.Grid

/-!
# An exact bridge between two different spectra

For a polynomial verifier one may use sparse matrices indexed
by witnesses for the second source, with one proposed accepting
witness for the first. Their low eigenvalues together with an
inert zero level are exactly the comparison frequencies. In this
construction the unary clock is used only for the P comparisons.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.Shift

open QGCT.Comparison QGCT.Uniform QGCT.Uniform.Level Filter Cslib Cslib.Complexity
open Turing.MultiTapeTM

variable (D : Description) (s : Bool)

def localBlock (w : Word) (z : D.Witness (left w)) :=
  block (D.test (left w) z) (D.test (right w)) (frequency (score s w))

def lowBand : Set ℝ :=
  {l | l = 0 ∨ (l < 2 ∧ ∃ w : Word, ∃ z, value (localBlock D s w z) l)}

theorem proposed (x : Word) : x ∈ D.language ↔ ∃ z, D.test x z = true :=
  (D.mem_iff_count _).trans (Phase.count_pos _)

theorem absent (x : Word) : x ∉ D.language ↔ ∀ z, D.test x z = false := by
  simp only [proposed,not_exists,Bool.eq_false_iff]

theorem at_record (w : Word) {l : ℝ} (hl : l < 2) :
    (∃ z, value (localBlock D s w z) l) ↔
      left w ∈ D.language ∧ right w ∉ D.language ∧ l = frequency (score s w) := by
  simp only [localBlock,low (freq_nonneg _) hl,proposed D (left w),absent D (right w),
    exists_and_right]

theorem local_level {x y : Word} {k : ℕ} (hx : x ∈ D.language)
    (hy : y ∉ D.language) (hc : Compatible s k x y) :
    ∀ᶠ t in atTop, ∃ z, value (localBlock D s (encode x y k t) z) (frequency k) := by
  filter_upwards [hc.complete] with t ht
  rw [at_record _ _ _ ((freq_lt k).trans (by norm_num))]
  simp [ht,hx,hy]

theorem level_iff {k : ℕ} (hk : 0 < k) :
    frequency k ∈ lowBand D s ↔
      ∃ x ∈ D.language, ∃ y ∉ D.language, Compatible s k x y := by
  constructor
  · rintro (hz|⟨hl,w,hw⟩)
    · exact (hk.ne (ordered.injective (freq_zero.trans hz.symm))).elim
    obtain ⟨ha,hb,he⟩ := (at_record _ _ _ hl).mp hw
    have ht := ordered.injective he
    rw [ht] at hk ⊢
    exact ⟨_,ha,_,hb,accepted hk⟩
  rintro ⟨x,hx,y,hy,hc⟩
  obtain ⟨t,ht⟩ := (local_level D s hx hy hc).exists
  exact Or.inr ⟨(freq_lt k).trans (by norm_num),_,ht⟩

theorem identification {i : ℕ} (hi : Decides i D.language) :
    lowBand D s = grid s i := by
  apply Set.Subset.antisymm
  · rintro l (rfl|⟨hl,w,hw⟩)
    · exact ⟨0,zero_mem _ _,freq_zero⟩
    obtain ⟨ha,hb,he⟩ := (at_record _ _ _ hl).mp hw
    rw [he,in_grid]
    by_cases hz : score s w = 0
    · rw [hz]; exact zero_mem _ _
    obtain ⟨t,ht⟩ := (hi.repeats ha hb (accepted (Nat.pos_of_ne_zero hz))).exists
    exact ⟨_,ht⟩
  rintro _ ⟨k,hk,rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl|hp
  · exact Or.inl freq_zero
  exact (level_iff D s hp).mpr (hi.witness hp hk)

theorem finite_iff : (lowBand D s).Finite ↔ Easy s D.language := by
  obtain ⟨i,hi⟩ := indexed (isDecidable_of_mem_EXP (NP_subset_EXP D.in_NP))
  rw [identification _ _ hi,grid_finite hi]

theorem grid_iff : ¬Easy s D.language ↔ ∀ k, frequency k ∈ lowBand D s := by
  obtain ⟨i,hi⟩ := indexed (isDecidable_of_mem_EXP (NP_subset_EXP D.in_NP))
  rw [identification _ _ hi,hi.unbounded_iff]
  exact forall_congr' fun _ => in_grid.symm

theorem cycle (C : QGCT.Uniform.Cycle) :
    (P encBits = NP encBits ↔ (lowBand C.verifier false).Finite) ∧
    (P encBits ≠ NP encBits ↔ ∀ k, frequency k ∈ lowBand C.verifier false) :=
  ⟨C.easy_iff.symm.trans (finite_iff C.verifier false).symm,
    (not_congr C.easy_iff.symm).trans (grid_iff C.verifier false)⟩

theorem prefix_cycle (C : QGCT.Uniform.Cycle) (E : Lift C.verifier) :
    (P encBits = NP encBits ↔ (lowBand E.verifier true).Finite) ∧
    (P encBits ≠ NP encBits ↔ ∀ k, frequency k ∈ lowBand E.verifier true) :=
  ⟨(Lift.advice_iff (C := C) E).symm.trans (finite_iff E.verifier true).symm,
    (not_congr (Lift.advice_iff (C := C) E).symm).trans (grid_iff E.verifier true)⟩

end QGCT.Shift
