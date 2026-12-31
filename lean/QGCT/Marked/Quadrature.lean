module

public import QGCT.Marked.Finite

/-!
# From a positive quadrature on roots of unity to an actual device
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {I : Type} [Fintype I] [DecidableEq I] {q L : ℕ} {m : ℕ → ℝ}

theorem quadrature (z : I → ℂ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : 0 < q) (hz : ∀ i, z i ^ q = 1) (hm : m 0 = 1)
    (he : ∀ t : ℕ, t ≤ L → (∑ i, (p i : ℂ) * z i ^ t) = (m t : ℂ)) :
    Fintype.card I ∈ dimensions m L := by
  let U := diagonal z
  let v : I → ℂ := fun i => Real.sqrt (p i)
  have hv (t : ℕ) (ht : t ≤ L) : value v (U^t) = (m t : ℂ) := by
    rw [value,show U = diagonal z from rfl,diagonal_pow,← he _ ht]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    change star (v i) * (z i ^ t * v i) = _
    rw [show v i = (Real.sqrt (p i) : ℂ) from rfl,Complex.star_def,Complex.conj_ofReal,
      mul_comm (z i ^ t),← mul_assoc,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (hp i)]
  refine ⟨I,inferInstance,inferInstance,U,v,rfl,⟨?_,?_,hv⟩,q,hq,?_⟩
  · rw [show U = diagonal z from rfl,diagonal_conjTranspose,diagonal_mul_diagonal]
    have hh : (fun i => star z i * z i) = fun _ => 1 := by
      funext i
      change star (z i) * z i = 1
      rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
        Complex.norm_eq_one_of_pow_eq_one (hz i) hq.ne',one_pow,Complex.ofReal_one]
    rw [hh,diagonal_one]
  · simpa [value,hm] using hv 0 (Nat.zero_le _)
  · rw [show U = diagonal z from rfl,diagonal_pow,show z ^ q = fun _ => 1 from funext hz,
      diagonal_one]

end QGCT.Marked
