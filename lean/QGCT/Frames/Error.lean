module

public import QGCT.Frames.Pair

/-!
# Squared error attained by a common flat frame
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

namespace Flat
variable (F : Flat d ι)

theorem energy_row (a : ℝ) (x : BitString d) :
    ∑ y, (F.board a x y)^2 = (Fintype.card ι:ℝ) * (a^2 * 2^d) := by
  calc
    _ = ∑ y, ∑ i, (a * F.u i x) * (F.board a x y * F.v i y) := by
      refine sum_congr rfl fun y _ => ?_
      rw [sq]
      conv => lhs; lhs; unfold board; rw [Matrix.of_apply]
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = ∑ i, (F.u i x)^2 * (a^2 * 2^d) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, F.project]
      ring
    _ = _ := by rw [← sum_mul, F.first]

theorem correlation_row (a : ℝ) (x : BitString d) :
    ∑ y, kernel false x y * F.board a x y =
      Fintype.card ι * (a * Real.sqrt (2^d)) := by
  simp only [board, Matrix.of_apply, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i, (F.u i x)^2 * (a * Real.sqrt (2^d)) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_left_comm (kernel false x _) (a * F.u i x), ← mul_sum, F.change]
      ring
    _ = _ := by rw [← sum_mul, F.first]

theorem exact (a : ℝ) :
    loss (F.board a) (exactMatrix false) univ =
      optimum d (Fintype.card ι) (a * Real.sqrt (2^d)) := by
  have he : mass (F.board a) univ =
      (2:ℝ)^d * (Fintype.card ι * (a^2 * 2^d)) := by
    unfold mass
    rw [sum_comm]
    simp [F.energy_row, BitString]
  have hp : pairing (F.board a) false univ =
      (2:ℝ)^d * (Fintype.card ι * (a * Real.sqrt (2^d))) := by
    simp [pairing, F.correlation_row, BitString]
  have hc : (↑(univ : Finset (BitString d)).card:ℝ) = 2^d := by simp [BitString]
  rw [expand, he, hp, hc, optimum, mul_pow a, Real.sq_sqrt (by positivity)]
  ring

include F in
theorem realizes (hc : Fintype.card ι = r) (ha : 0 ≤ a) (hb : a*r ≤ B) :
    optimum d r (a * Real.sqrt (2^d)) ∈ possible d r B := by
  subst r
  exact ⟨F.board a, F.rank a, F.budget ha hb, F.exact a⟩

end Flat
end QGCT.Frames
