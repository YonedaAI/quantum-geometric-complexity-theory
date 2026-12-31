module

public import QGCT.Contrast.Cosecant

/-!
# Both logarithmic bounds with the same leading constant
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real
variable {n : ℕ} [NeZero n]

theorem half_pos (k : ℕ) : 0 < half k := by unfold half;positivity
theorem half_succ (k : ℕ) : half (k+1) = half k + 1 := by unfold half;push_cast;ring

theorem half_log_step (k : ℕ) :
    (half (k+1))⁻¹ ≤ log (half (k+1)) - log (half k) ∧
    log (half (k+1)) - log (half k) ≤ (half k)⁻¹ := by
  have hx := half_pos k
  have hy := half_pos (k+1)
  rw [←log_div hy.ne' hx.ne']
  constructor
  · refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos (div_pos hy hx))
    rw [inv_div]
    field_simp
    linarith only [half_succ k]
  refine (log_le_sub_one_of_pos (div_pos hy hx)).trans_eq ?_
  field_simp
  linarith only [half_succ k]

theorem log_sum (n : ℕ) :
    log (2*n+1) ≤ (∑ a : Fin n, term a) ∧
      (∑ a : Fin n, term a) ≤ log (2*n+1) + 2 := by
  let f (k : ℕ) := log (half k)
  let g (k : ℕ) := (half k)⁻¹
  have hh : log (2*n+1) = f n - f 0 := by
    rw [show 2*(n:ℝ)+1 = half n/half 0 by simp [half];ring,log_div (half_pos _).ne' (half_pos _).ne']
  have h1 := sum_le_sum (s:=range n) (fun k _ => (half_log_step k).2)
  have h2 := sum_le_sum (s:=range n) (fun k _ => (half_log_step k).1)
  change (∑ k ∈ range n, (f (k+1) - f k)) ≤ ∑ k ∈ range n, g k at h1
  change (∑ k ∈ range n, g (k+1)) ≤ ∑ k ∈ range n, (f (k+1)-f k) at h2
  rw [sum_range_sub] at h1 h2
  rw [hh]
  change _ ≤ (∑ a : Fin n, g a.val) ∧ (∑ a : Fin n, g a.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  have ht := sum_range_sub g n
  rw [sum_sub_distrib] at ht
  have hp : 0 ≤ g n := (inv_pos.mpr (half_pos _)).le
  have hz : g 0 = 2 := by norm_num [g,half]
  exact ⟨h1,by linarith only [h2,ht,hp,hz]⟩

theorem width_bounds (n : ℕ) [NeZero n] :
    2*(log (2*n+1)-1) ≤ π * width n ∧ π*width n ≤ 2*(log (2*n+1)+2) := by
  have h1 := sum_le_sum (s:=univ) (fun a _ => (weight_sandwich (n:=n) a).1)
  have h2 := sum_le_sum (s:=univ) (fun a _ => (weight_sandwich (n:=n) a).2)
  have hr : (∑ a : Fin n, term (Fin.rev a)) = ∑ a : Fin n, term a := Equiv.sum_comp Fin.revPerm term
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,hr,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_inv_cancel₀ (size_pos n).ne',mul_one] at h1 h2
  unfold width
  constructor
  · linarith only [h1,(log_sum n).1]
  linarith only [h2,(log_sum n).2]
end QGCT.Contrast
