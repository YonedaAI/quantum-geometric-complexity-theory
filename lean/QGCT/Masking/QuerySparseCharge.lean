module

public import QGCT.Masking.QuerySparseUpdate

/-!
# The total cost of a step in the upper barrier argument

Measure the potential on the original columns. The frame bound then
controls the potential increase after each rank-one update, and no
trace estimate in the ambient Hilbert space is required.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Sparsify

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {I : Type*} [Fintype I] {x : I → H} {p : I → ℝ} {R w σ : ℝ}
    {A V Y : Module.End ℂ H}

def Frame (x : I → H) : Prop := ∀ z, ∑ i, ‖inner ℂ z (x i)‖^2 ≤ ‖z‖^2

def potential (x : I → H) (V : Module.End ℂ H) := ∑ i, prob V (x i)

def slack (x : I → H) (V Y : Module.End ℂ H) :=
  1 + potential x V - potential x Y

def charge (Y : Module.End ℂ H) (R σ : ℝ) (x : H) (p : ℝ) :=
  prob Y x + ‖Y x‖^2 / σ + R*p^2

theorem release (x : I → H) (h : Pair A V) (h' : Pair (move A (1/R)) Y) (hr : 0 < R) :
    potential x Y ≤ potential x V ∧ 0 < slack x V Y ∧
    (∑ i, ‖Y (x i)‖^2) / slack x V Y ≤ R := by
  have hh := sum_le_sum (s := univ) (fun i _ => h.decrease h' (x i))
  rw [← mul_sum,sum_sub_distrib] at hh
  have hp := sum_nonneg (s := univ) (fun i _ => sq_nonneg ‖Y (x i)‖)
  have hl : 0 ≤ 1/R * ∑ i, ‖Y (x i)‖^2 := by positivity
  unfold slack potential
  have he : 0 < 1 + ∑ i, prob V (x i) - ∑ i, prob Y (x i) := by linarith
  refine ⟨by linarith,he,(div_le_iff₀ he).mpr ?_⟩
  rw [one_div,inv_mul_le_iff₀ hr] at hh
  linarith only [hh,hr]

theorem total_charge (h : Pair A V) (h' : Pair (move A (1/R)) Y)
    (hr : 0 < R) (hp : ∑ i, p i^2 ≤ 1) (hv : potential x V ≤ 2*R) :
    ∑ i, charge Y R (slack x V Y) (x i) (p i) ≤ 4*R := by
  obtain ⟨he,_,hh⟩ := release x h h' hr
  simp only [charge,sum_add_distrib,← sum_div,← mul_sum]
  unfold potential at he hv
  linarith only [he,hh,mul_le_mul_of_nonneg_left hp hr.le,hv]

theorem charge_safe (h : Pair A Y) (hr : 0 < R) (hs : 0 < σ)
    (hw : 0 < w) (y : H) (b : ℝ) (hh : w * charge Y R σ y b < 1) :
    w * b^2 ≤ 1/R ∧ w * prob Y y < 1 ∧ fee Y y w * ‖Y y‖^2 ≤ σ := by
  have he := h.pos_inv y
  unfold charge at hh
  have hu : w * prob Y y < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity : 0 ≤ ‖Y y‖^2/σ)).trans
      (le_add_of_nonneg_right (by positivity))) hw.le) hh
  have ht : w * (R*b^2) < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) hw.le) hh
  refine ⟨(le_div_iff₀ hr).mpr (by linarith only [ht]),hu,?_⟩
  rw [fee,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hu)]
  field_simp at hh
  linarith only [hh,show 0 ≤ w*R*b^2*σ by positivity]

theorem potential_update (hx : Frame x) (hw : 0 < w)
    (y : H) (hu : w * prob Y y < 1) :
    potential x (bump Y (Y y) (fee Y y w)) ≤ potential x Y + fee Y y w * ‖Y y‖^2 := by
  simp only [potential,bump_eval,sum_add_distrib,← mul_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hx (Y y))
    (div_nonneg hw.le (sub_pos.mpr hu).le)) _

end Coherent.Sparsify

end QGCT.Masking
