module

public import QGCT.Chirality.Transfer

/-!
# A signed integer readout with a certified roundoff bound
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def encode (q : ℕ) (x : ℝ) : ℤ := ⌊x * (q:ℝ)⌋

def decode (q : ℕ) (k : ℤ) : ℝ := k / (q:ℝ)

def pair (q : ℕ) (z : ℂ) : ℤ × ℤ := (encode q z.re,encode q z.im)
def readPair (q : ℕ) (p : ℤ × ℤ) : ℂ := ⟨decode q p.1,decode q p.2⟩

variable {q : ℕ} {x : ℝ} {z : ℂ}

theorem bounded (h : |x| ≤ 1) (hq : 0 < q) : |encode q x| ≤ (q:ℤ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [abs_le]
  constructor
  · rw [encode,Int.le_floor]
    push_cast
    simpa using mul_le_mul_of_nonneg_right (abs_le.mp h).1 hp.le
  rw [encode]
  have hl := (Int.floor_le (x * (q:ℝ))).trans
    (mul_le_mul_of_nonneg_right (abs_le.mp h).2 hp.le)
  rw [one_mul] at hl
  exact_mod_cast hl

theorem fits_pair (h : ‖z‖ ≤ 1) (hq : 0 < q) :
    |(pair q z).1| ≤ (q:ℤ) ∧ |(pair q z).2| ≤ (q:ℤ) :=
  ⟨bounded ((Complex.abs_re_le_norm z).trans h) hq,
    bounded ((Complex.abs_im_le_norm z).trans h) hq⟩

theorem roundoff (x : ℝ) (hq : 0 < q) : |x - decode q (encode q x)| ≤ 1 / q := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  unfold decode encode
  conv_lhs => arg 1; lhs; rw [← mul_div_cancel_right₀ x hp.ne']
  rw [← sub_div,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (x * q)]

theorem complex_roundoff (z : ℂ) (hq : 0 < q) :
    ‖z - readPair q (pair q z)‖ ≤ 2 / q := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,show (2:ℝ) / q = 1 / q + 1 / q by ring]
  exact add_le_add (roundoff _ hq) (roundoff _ hq)

end QGCT.Chirality
