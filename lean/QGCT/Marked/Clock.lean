module

public import QGCT.Marked.Mixture

/-!
# Exact simulation by one diagonal unitary with a marked state
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


open QGCT.Spectral

variable {W : Type*} [Fintype W] [DecidableEq W] {n L d : ℕ} {p a : ℕ → ℝ}

def value (v : W → ℂ) (B : Matrix W W ℂ) : ℂ := star v ⬝ᵥ B *ᵥ v

structure Matches (U : Matrix W W ℂ) (v : W → ℂ) (m : ℕ → ℝ) (L : ℕ) : Prop where
  unitary : Uᴴ * U = 1
  normalized : star v ⬝ᵥ v = 1
  observe : ∀ d : ℕ, d ≤ L → value v (U ^ d) = (m d : ℂ)

def clock (n : ℕ) : Matrix (Modes n) (Modes n) ℂ :=
  diagonal fun z => z.val

theorem unitary (hn : 0 < n) : (clock n)ᴴ * clock n = 1 := by
  rw [clock,diagonal_conjTranspose,diagonal_mul_diagonal]
  have he : (fun z : Modes n => star (fun w : Modes n => w.val) z * z.val) = fun _ => 1 := by
    funext z
    change star z.val * z.val = 1
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      norm hn,one_pow,Complex.ofReal_one]
  rw [he,diagonal_one]

theorem returns (hn : 0 < n) : clock n ^ n = 1 := by
  rw [clock,diagonal_pow,show (fun z : Modes n => z.val) ^ n = fun _ => 1 from funext (power hn),
    diagonal_one]

def state (p a : ℕ → ℝ) (L : ℕ) (z : Modes (2*L)) : ℂ :=
  Real.sqrt (mixture p a L z)

theorem expectation (h : Data p a) (ha : ∀ i, a i < 1) (hL : 0 < L) (hd : d ≤ L) :
    value (state p a L) (clock (2*L) ^ d) = (moment p a d : ℂ) := by
  rw [value,clock,diagonal_pow,← mixed h ha hL hd]
  refine sum_congr rfl fun z _ => ?_
  rw [mulVec_diagonal]
  change star (state p a L z) * (z.val ^ d * state p a L z) = _
  rw [state,Complex.star_def,Complex.conj_ofReal,mul_comm (z.val ^ d),← mul_assoc,← pow_two,
    ← Complex.ofReal_pow,Real.sq_sqrt (mixture_nonneg h ha hL z)]

theorem realizes (h : Data p a) (ha : ∀ i, a i < 1) (hp : HasSum p 1) (hL : 0 < L) :
    Matches (clock (2*L)) (state p a L) (moment p a) L := by
  refine ⟨unitary (by omega),?_,fun _ hd => expectation h ha hL hd⟩
  have hzero := expectation h ha hL (Nat.zero_le L)
  simpa [value,moment,hp.tsum_eq] using hzero

end QGCT.Marked
