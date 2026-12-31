module

public import QGCT.Marked.Scalars

/-!
# Propagation for linear tests over the algebraic numbers

A test may be chosen after the horizon and the dimension are known.
No absolute continuity, boundedness, or compatibility with complex
conjugation is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {W : Type*} [Fintype W] [DecidableEq W] {n L : ℕ} {U : Matrix W W ℂ}
  {v : W → ℂ} {m : ℕ → ℝ}

theorem left_test (hn : 0 < n) (hu : U ^ n = 1) (u v : W → ℂ) (c : ℂ) (f : Test)
    (hi : ∀ t : ℕ, 0 < t → t ≤ Fintype.card W →
      IsIntegral ℤ (c * f (star u ⬝ᵥ (U ^ t) *ᵥ v))) :
    IsIntegral ℤ (c * f (star u ⬝ᵥ v)) := by
  obtain ⟨z,a,hz,he⟩ := amplitudes hn hu u v 1
  let b := fun i => c * f (a i)
  have hf (t : ℕ) : wave univ z b t = c * f (star u ⬝ᵥ (U ^ t) *ᵥ v) := by
    have hh := he t
    rw [one_mul] at hh
    rw [← hh,wave,wave,map_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hm : z i ∈ Alg := mem_algebraicClosure_iff'.mpr
      (IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one))
    rw [mul_comm (a i),test_mul f _ _ (pow_mem hm t)]
    unfold b
    ring
  have h := recover hn univ hz b (fun t ht hl => by
    rw [hf]
    exact hi t ht (by simpa using hl))
  rwa [hf,pow_zero,one_mulVec] at h

theorem Matches.spread (hv : Matches U v m L) (hn : 0 < n) (hu : U ^ n = 1)
    (c : ℂ) (f : Test)
    (hb : ∀ j, j ≤ L → 2*j ≤ Fintype.card W → IsIntegral ℤ (c * f (m j : ℂ))) :
    ∀ j, j ≤ L → IsIntegral ℤ (c * f (m j : ℂ)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hh : 2*j ≤ Fintype.card W
    · exact hb j hj hh
    have he (t : ℕ) (ht : t ≤ 2*j) :
        star (U ^ j *ᵥ v) ⬝ᵥ (U ^ t *ᵥ v) = (m (j-t + (t-j)) : ℂ) :=
      hv.symmetric (by omega)
    have h0 := he 0 (by omega)
    rw [pow_zero,one_mulVec,Nat.sub_zero,Nat.zero_sub,add_zero] at h0
    rw [← h0]
    refine left_test hn hu _ _ _ _ fun t ht ht' => ?_
    rw [he _ (by omega)]
    exact ih _ (by omega) (by omega)

end QGCT.Marked
