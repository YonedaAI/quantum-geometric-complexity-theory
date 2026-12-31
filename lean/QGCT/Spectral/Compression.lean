module

public import QGCT.Spectral.Truncation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

/-!
# Exact factorization of a finite moment matrix by its visible modes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped Classical

namespace QGCT.Spectral


def visible (a : ℕ → ℝ) (M : ℕ) := (range M).image a

def table (a : ℕ → ℝ) (M d : ℕ) :=
  Complex.ofRealHom.mapMatrix (hankel (cut M) a d)

def loadAt (a : ℕ → ℝ) (M : ℕ) (z : ℝ) :=
  ∑ j ∈ range M with a j = z, (mass j : ℂ)

def front (a : ℕ → ℝ) (M d : ℕ) : Matrix (Fin d) (visible a M) ℂ :=
  .of fun r z => (z.val : ℂ) ^ r.val

def back (a : ℕ → ℝ) (M d : ℕ) : Matrix (visible a M) (Fin d) ℂ :=
  .of fun z c => loadAt a M z.val * (z.val : ℂ) ^ c.val

theorem group (a : ℕ → ℝ) (M b c : ℕ) :
    ∑ z ∈ visible a M, (z : ℂ)^b * (loadAt a M z * (z : ℂ)^c) =
      (moment (cut M) a (b+c) : ℂ) := by
  rw [cut_eq,Complex.ofReal_sum]
  apply sum_image'
  intro j _
  rw [loadAt,sum_mul,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [(mem_filter.mp hk).2,Complex.ofReal_mul,Complex.ofReal_pow,pow_add]
  ring

theorem factor (a : ℕ → ℝ) (M d : ℕ) : front a M d * back a M d = table a M d := by
  ext r c
  rw [Matrix.mul_apply]
  have h := sum_attach (visible a M) (fun z => (z:ℂ)^r.val * (loadAt a M z * (z:ℂ)^c.val))
  rw [attach_eq_univ] at h
  exact h.trans (group a M _ _)

theorem rank_cap (a : ℕ → ℝ) (M d : ℕ) :
    (table a M d).rank ≤ (visible a M).card := by
  rw [← factor]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_coe _))

end QGCT.Spectral
