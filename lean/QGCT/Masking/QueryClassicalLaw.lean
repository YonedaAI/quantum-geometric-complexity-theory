module

public import QGCT.Masking.QueryFreeLow

/-!
# Total variation by optimal adaptive decisions

The acceptance of a deterministic adaptive experiment followed by
an arbitrary randomized decision is a bounded transcript weight.
A deterministic final decision already maximizes the gap.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.ClassicalPath

open Cycles (Policy observed row)

variable {n t d c : ℕ} {E : Experiment n t} {P : Policy n d}
    {w : BitString d → ℝ}

def Follows (E : Experiment n t) (P : Policy n d) (w : BitString d → ℝ) :=
  ∀ (u : BooleanFunction n) y, P.consistent u y → E.accept u = w y

theorem Follows.sum (h : Follows E P w) (f : BooleanFunction n) (c : ℕ) :
    observed E f c = ∑ y, P.count f c y * w y := by
  unfold observed Policy.count Cycles.hits
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  obtain ⟨z,hz,hu⟩ := P.path (row f c a)
  rw [sum_eq_single_of_mem z (mem_univ _),ite_eq_left (show Cycles.outcomes f c (P.addr z) a = z from funext hz),one_mul]
  · exact h _ _ hz
  intro y _ hy
  rw [ite_eq_right (fun (he : Cycles.outcomes f c (P.addr y) a = y) => hy (hu _ (fun i => congrFun he i))),zero_mul]

theorem Follows.center (h : Follows E P w) (f g : BooleanFunction n) (c : ℕ) :
    2*(observed E f c - observed E g c) =
      ∑ y, (P.count f c y - P.count g c y) * (2*w y - 1) := by
  rw [h.sum,h.sum]
  simp_rw [sub_mul,mul_sub,mul_one,mul_left_comm (P.count _ _ _) 2]
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    P.total_count,P.total_count]
  ring

theorem Follows.bound (h : Follows E P w) (hw : ∀ y, 0 ≤ w y ∧ w y ≤ 1)
    (f g : BooleanFunction n) (c : ℕ) :
    Dense.distance E c f g ≤ P.tv f g c := by
  have hc : 0 < ((2:ℝ)^n)^c := by positivity
  rw [Dense.distance,Policy.tv,div_le_div_iff₀ hc (by positivity),
    ← mul_assoc,mul_comm _ 2,mul_le_mul_iff_left₀ hc]
  have hh := congrArg abs (h.center f g c)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  rw [hh]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro y _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [hw y]))

def best (P : Policy n d) (f g : BooleanFunction n) (c : ℕ) (y : BitString d) : Bool :=
  decide (P.count g c y ≤ P.count f c y)

def weight (b : Bool) : ℝ := if b then 1 else 0

theorem optimum (f g : BooleanFunction n) (c : ℕ)
    (h : Follows E P (weight ∘ best P f g c)) :
    Dense.distance E c f g = P.tv f g c := by
  have he (y) : (P.count f c y - P.count g c y) * (2*(weight ∘ best P f g c) y - 1) =
      |P.count f c y - P.count g c y| := by
    by_cases hh : P.count g c y ≤ P.count f c y
    · simp [weight,best,hh,abs_of_nonneg (sub_nonneg.mpr hh)]
      ring
    simp [weight,best,hh,abs_of_neg (sub_neg.mpr (lt_of_not_ge hh))]
  have hh := h.center f g c
  simp_rw [he] at hh
  have hp : 0 ≤ observed E f c - observed E g c := by
    have hl := hh.trans_ge (sum_nonneg (s := univ) fun i _ =>
      abs_nonneg (P.count f c i - P.count g c i))
    linarith
  rw [Dense.distance,Policy.tv,abs_of_nonneg hp,← hh]
  field_simp

end Coherent.ClassicalPath

end QGCT.Masking
