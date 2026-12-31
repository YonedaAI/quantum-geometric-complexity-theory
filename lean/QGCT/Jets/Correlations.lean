module

public import QGCT.Jets.Transfer
public import QGCT.Jets.Recurrence

/-!
# A dichotomy for correlations measured on the fixed state
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

open QGCT.Spectral QGCT.Jets
open scoped Topology

namespace QGCT.Comparison

theorem raw (s : Bool) (i : ℕ) :
    correlation s i = moments (share s i) frequency := by
  funext n
  rw [← at_origin,transform,(law s i).derivatives]
  simp [jet,Jets.term,Jets.coeff,moments]

variable {A : Set Word} {i : ℕ}

theorem Decides.recurrence (hi : Decides i A) (s : Bool) :
    (Easy s A ↔ Jets.Linear (correlation s i)) ∧
    (Easy s A ↔ Recurrence (correlation s i)) := by
  rw [raw]
  have he (h : Easy s A) : Jets.Linear (moments (share s i) frequency) := by
    obtain ⟨_,hK⟩ := hi.share_bound h
    exact (law s i).finite_linear hK
  have hn (h : Recurrence (moments (share s i) frequency)) : Easy s A := by
    by_contra hne
    exact (law s i).full_no_recurrence (hi.support hne) freq_zero h
  exact ⟨⟨he,fun h => hn h.recurrent⟩,⟨fun h => (he h).recurrent,hn⟩⟩

theorem cycle_recurrence (C : Cycle) {i : ℕ} (hi : Decides i C.verifier.language) :
    (P encBits = NP encBits ↔ Jets.Linear (correlation false i)) ∧
    (P encBits ≠ NP encBits ↔ ¬Recurrence (correlation false i)) :=
  ⟨C.easy_iff.symm.trans (hi.recurrence false).1,
    not_congr (C.easy_iff.symm.trans (hi.recurrence false).2)⟩

end QGCT.Comparison
