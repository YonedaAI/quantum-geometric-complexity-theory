module

public import QGCT.Holography.Boundary
public import QGCT.TensorPricing.TriangleRank

/-!
# The erased Gram matrices determine the entire recoverable algebra
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Holography

open Matrix
open scoped ComplexConjugate
variable {I A E : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable {V : E → Matrix A I ℂ} {X Y : Matrix I I ℂ}

/-- The Gram matrix of the erased amplitudes conditional on label i.
For a normalized codeword this is the transpose of its erased density matrix. -/
def profile (V : E → Matrix A I ℂ) (i : I) : Matrix E E ℂ :=
  Matrix.of fun e f => ((V e)ᴴ * V f) i i

def Labels (V : E → Matrix A I ℂ) := ∀ i, Recovers V (Matrix.single i i 1)

/-- Distinct labels have orthogonal accessible supports. -/
theorem Labels.diagonal (h : Labels V) (e f : E) :
    (V e)ᴴ * V f = Matrix.diagonal fun i => profile V i e f := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    rfl
  rw [Matrix.diagonal_apply_ne _ hij]
  obtain ⟨B,hB⟩ := h j
  have hz : (V e)ᴴ * V f * Matrix.single j j 1 =
      Matrix.single j j 1 * ((V e)ᴴ * V f) := by
    rw [Matrix.mul_assoc,←(hB f).1,←Matrix.mul_assoc,(hB e).2,Matrix.mul_assoc]
  have hh := congrArg (fun M : Matrix I I ℂ => M i j) hz
  simpa only [mul_single_apply_same,mul_one,single_mul_apply_of_ne _ _ _ _ _ hij] using hh

variable [Fintype E]

/-- All matrix units inside one profile are available. No operation between
different profiles can be recovered, including with a nondiagonal representative. -/
theorem Labels.permitted (h : Labels V) :
    Recovers V X ↔ ∀ i j, X i j ≠ 0 → profile V i = profile V j := by
  rw [recovery_iff]
  constructor
  · intro hv i j hne
    ext e f
    have hh := hv e f
    rw [h.diagonal] at hh
    have he := congrArg (fun M : Matrix I I ℂ => M i j) hh
    simp only [diagonal_mul,mul_diagonal] at he
    exact mul_right_cancel₀ hne (he.trans (mul_comm _ _))
  intro hp e f
  rw [h.diagonal]
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases hz : X i j = 0
  · rw [hz,mul_zero,zero_mul]
  rw [hp i j hz,mul_comm]

theorem Labels.full (h : Labels V) (hx : Recovers V X) (hne : ∀ i j, X i j ≠ 0) :
    ∀ M, Recovers V M := by
  have he := h.permitted.mp hx
  exact fun _ => h.permitted.mpr fun i j _ => he i j (hne i j)
end QGCT.Holography
