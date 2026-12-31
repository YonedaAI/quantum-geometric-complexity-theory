module

public import QGCT.Contrast.Waves

/-!
# Finite mode selection under any joint distribution
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Matrix
variable {n : ℕ} [NeZero n] {w : Board n}

def penalty (w R : Board n) := mean w fun i j => (R i j)^2

theorem improve (hw : Law w) (R : Board n) :
    ∃ k, penalty w (R + harmonic k - order n) ≤ penalty w R + ((width n)^2-1) := by
  obtain ⟨k,hk⟩ := favorable w R
  refine ⟨k,?_⟩
  have h := mean_mono (g:=fun i j => (R i j)^2 + ((width n)^2 - 1) +
    2*(R i j-order n i j)*(harmonic k i j-order n i j))
    (f:=fun i j => (R i j+harmonic k i j-order n i j)^2) hw (fun i j => one_step k i j (R i j))
  rw [mean_add,mean_add,mean_const hw] at h
  exact h.trans (add_le_of_nonpos_right hk)

theorem sample_sum (hw : Law w) (m : ℕ) :
    ∃ A : Board n, A.rank ≤ 2*m ∧ penalty w (A - (m:ℝ) • order n) ≤ m*((width n)^2-1) := by
  induction m with
  | zero => exact ⟨0,by simp,by simp [penalty,mean]⟩
  | succ m ih =>
    obtain ⟨A,hr,ha⟩ := ih
    obtain ⟨k,hk⟩ := improve hw (A - (m:ℝ) • order n)
    refine ⟨A+harmonic k,?_,?_⟩
    · exact (rank_plus _ _).trans ((Nat.add_le_add hr (harmonic_rank k)).trans_eq (by ring))
    rw [Nat.cast_succ,add_smul,one_smul,show A + harmonic k - ((m:ℝ) • order n + order n) =
      A - (m:ℝ) • order n + harmonic k - order n by abel]
    exact hk.trans (by linarith only [ha])

theorem sampling (hw : Law w) {m : ℕ} (hm : 0 < m) :
    ∃ A : Board n, A.rank ≤ 2*m ∧ (m:ℝ)*mse w (order n) A ≤ (width n)^2-1 := by
  obtain ⟨A,hr,ha⟩ := sample_sum hw m
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  let B := (m:ℝ)⁻¹ • A
  refine ⟨B,?_,?_⟩
  · rw [show B = (m:ℝ)⁻¹ • A from rfl,
      rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hp.ne'))]
    exact hr
  have he (i j : Fin n) :
      ((A - (m:ℝ) • order n) i j)^2 = m*(m*(order n i j - B i j)^2) := by
    simp only [B,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    field_simp
    ring
  simp only [penalty,he,mean_mul] at ha
  exact le_of_mul_le_mul_left ha hp
end QGCT.Contrast
