module

public import QGCT.Return.Disagreement

/-!
# Cofinite local equality recovers the full periodic conjugacy class
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℂ} {n : ℕ}

open Langlands.Arithmetic Filter
variable (k : Type*) [Field k] [Fintype k]

theorem large_odd (S : Finset (Place k)) : ∃ P : Place k, P ∉ S ∧ Odd (degree P) := by
  let z := ∑ P ∈ S, degree P
  let m := 2*z+1
  have ho : Odd m := ⟨z,rfl⟩
  have hp := odd_positive ho
  have hbig : z < Nat.card k ^ m :=
    lt_trans (show z < m by unfold m;omega)
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left Finite.one_lt_card _))
  have hn : ¬ splitPlaces k m ⊆ S := by
    intro h
    apply hbig.not_ge
    rw [← sum_degree_splitPlaces k hp]
    exact Finset.sum_le_sum_of_subset h
  obtain ⟨P,hP,hnP⟩ := Finset.not_subset.mp hn
  refine ⟨P,hnP,Nat.not_even_iff_odd.mp fun he => ?_⟩
  exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp he).trans ((mem_splitPlaces k hp P).mp hP)))

variable {L : ℕ} [NeZero L] {u v : I → Fin L} {U V : GL I ℂ}

theorem cofinite_iff (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V^(L+L) = 1) :
    (∀ᶠ P : Place k in cofinite, denominator U P = denominator V P) ↔ IsConj U V := by
  rw [rigid hu hv hU hV]
  constructor
  · intro h
    have hn := eventually_cofinite.mp h
    obtain ⟨P,hP,hodd⟩ := large_odd k hn.toFinset
    have he : denominator U P = denominator V P :=
      by_contradiction fun h' => hP (hn.mem_toFinset.mpr h')
    exact ((place_iff hu hv hU hV P).mp he).resolve_left (detects_odd L hodd)
  intro r
  exact Eventually.of_forall fun P => (place_iff hu hv hU hV P).mpr (Or.inr r)

theorem odd_distance (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V^(L+L) = 1) {m : ℕ} (hm : Odd m) :
    errors k (splitPlaces k m) (denominator U) (denominator V) =
      if (U.val-1).rank = (V.val-1).rank then 0 else Nat.card k ^ m := by
  simpa using discrepancy k hu hv hU hV 0 hm
end QGCT.Return
