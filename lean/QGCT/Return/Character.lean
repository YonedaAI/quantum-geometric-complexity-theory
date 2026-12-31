module

public import QGCT.Return.Average
public import QGCT.Return.Grade

/-!
# Only the first return contributes to the correction rank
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

variable {L : ℕ} [NeZero L] {t : I → Fin L}

theorem two_traces (hg : Graded t A) :
    (∑ j ∈ range (L+L), (A^j).trace) = (Fintype.card I:ℂ) + (A^L).trace := by
  rw [sum_range_add]
  have he (k : ℕ) (hk : L ∣ k) :
      (∑ j ∈ range L, (A^(k+j)).trace) = (A^k).trace := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (NeZero.pos L)) _, Nat.add_zero]
    intro j hj hn
    apply vanishes hg
    exact fun h => hn (Nat.eq_zero_of_dvd_of_lt
      ((Nat.dvd_add_right hk).mp h) (mem_range.mp hj))
  have hz := he 0 (dvd_zero _)
  simp only [zero_add,pow_zero,trace_one] at hz
  rw [hz,he L (dvd_refl _)]

theorem return_character (hg : Graded t A) (hp : A^(L+L) = 1) :
    (A^L).trace + 2 * (L:ℂ) * ((A-1).rank:ℂ) =
      (2*(L:ℂ)-1) * (Fintype.card I:ℂ) := by
  have h := character hp (Nat.ne_of_gt (Nat.add_pos_left (NeZero.pos L) _))
  rw [two_traces hg,Nat.cast_add] at h
  linear_combination h

theorem return_rank (hg : Graded t A) (hp : A^(L+L) = 1) :
    (A^L - 1).rank + (L-1) * Fintype.card I = L * (A-1).rank := by
  have ht : (A^L)^2 = 1 := by rw [sq,← pow_add,hp]
  have h := character ht (by decide)
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,pow_zero,trace_one,
    pow_one] at h
  apply Nat.cast_injective (R:=ℂ)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (NeZero.pos L),Nat.cast_one]
  norm_num at h
  linear_combination (h - return_character hg hp) / 2
end QGCT.Return
