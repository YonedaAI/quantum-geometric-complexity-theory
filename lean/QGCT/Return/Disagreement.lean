module

public import QGCT.Return.Visible

/-!
# An exact finite discrepancy law for periodic Euler data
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

open Langlands.Arithmetic
variable (k : Type*) [Field k] [Fintype k]

def errors (S : Finset (Place k)) (f g : Place k → PowerSeries ℂ) :=
  ∑ P ∈ S, if f P = g P then 0 else degree P

omit [Fintype k] in
theorem error_triangle (S : Finset (Place k)) (f g h : Place k → PowerSeries ℂ) :
    errors k S f h ≤ errors k S f g + errors k S h g := by
  unfold errors
  rw [← sum_add_distrib]
  refine sum_le_sum (fun P _ => ?_)
  by_cases he : f P = g P
  · by_cases ht : h P = g P
    · simp only [he,ht,ite_true,le_refl,zero_add]
    simp [he,ht,Ne.symm ht]
  simp only [ite_eq_right he]
  split <;> omega

variable {L : ℕ} [NeZero L] {u v : I → Fin L} {U V : GL I ℂ}

theorem discrepancy (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V^(L+L) = 1) {m : ℕ} (a : ℕ) (hm : Odd m) :
    errors k (splitPlaces k (2^a*m)) (denominator U) (denominator V) =
      if (U.val-1).rank = (V.val-1).rank then 0 else Nat.card k ^ (Nat.gcd (2^a) L * m) := by
  unfold errors
  by_cases he : (U.val-1).rank = (V.val-1).rank
  · simp [place_iff hu hv hU hV,he]
  rw [ite_eq_right he,←population k (NeZero.pos L) a hm,visible,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P _
  simp [place_iff hu hv hU hV,he]

theorem robust_conjugacy (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V^(L+L) = 1) {m : ℕ} (a : ℕ) (hm : Odd m)
    (g : Place k → PowerSeries ℂ)
    (he : errors k (splitPlaces k (2^a*m)) (denominator U) g +
          errors k (splitPlaces k (2^a*m)) (denominator V) g <
          Nat.card k ^ (Nat.gcd (2^a) L * m)) : IsConj U V := by
  rw [rigid hu hv hU hV]
  by_contra hn
  have hb := (error_triangle k (splitPlaces k (2^a*m)) (denominator U) g (denominator V)).trans_lt he
  rw [discrepancy k hu hv hU hV a hm,ite_eq_right hn] at hb
  exact (lt_irrefl _) hb
end QGCT.Return
