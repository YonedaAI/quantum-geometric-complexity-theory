module

public import QGCT.Marked.Integral
public import QGCT.Marked.Dimension

/-!
# A dimension obstruction independent of return time

If one scalar makes the earlier real measurements algebraic integers
and fails at the next measurement, symmetry supplies a run of 2L−1
integral observations. A cyclic system with fewer than 2L modes would
force integrality at the missing endpoint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {W : Type*} [Fintype W] [DecidableEq W] {n d L i j : ℕ}
  {U : Matrix W W ℂ} {v : W → ℂ} {m : ℕ → ℝ}

theorem Matches.symmetric (hv : Matches U v m L)
    (hl : i-j + (j-i) ≤ L) :
    star (U ^ i *ᵥ v) ⬝ᵥ (U ^ j *ᵥ v) = (m (i-j + (j-i)) : ℂ) := by
  rcases le_total i j with he|he
  · rw [forward hv.unitary v he,hv.observe _ (by omega),Nat.sub_eq_zero_of_le he,zero_add]
  · rw [star_dotProduct,forward hv.unitary v he,hv.observe _ (by omega),
      Nat.sub_eq_zero_of_le he,add_zero,Complex.star_def,Complex.conj_ofReal]

def Jump (m : ℕ → ℝ) (d : ℕ) :=
  ∃ c : ℂ, (∀ i, i < d → IsIntegral ℤ (c * (m i : ℂ))) ∧ ¬ IsIntegral ℤ (c * (m d : ℂ))

theorem Matches.jump (hv : Matches U v m L) (hn : 0 < n) (hu : U ^ n = 1)
    (hd : d ≤ L) (hj : Jump m d) : 2*d ≤ Fintype.card W := by
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := hj
  apply hc'
  have he (t : ℕ) (ht : t ≤ 2*d) :
      star (U ^ d *ᵥ v) ⬝ᵥ (U ^ t *ᵥ v) = (m (d-t + (t-d)) : ℂ) :=
    hv.symmetric (by omega)
  have h0 := he 0 (by omega)
  rw [pow_zero,one_mulVec,Nat.sub_zero,Nat.zero_sub,add_zero] at h0
  rw [← h0]
  refine extends_left hn hu _ _ _ fun t ht ht' => ?_
  rw [he _ (by omega)]
  exact hc _ (by omega)

theorem rational {r : ℚ} :
    IsIntegral ℤ (r : ℂ) ↔ ∃ a : ℤ, (a : ℚ) = r := by
  rw [isIntegral_ratCast_iff,IsIntegrallyClosed.isIntegral_iff]
  simp

end QGCT.Marked
