module

public import QGCT.Masking.QueryDenseSample

/-!
# Measurement loss at a perturbed reference point

The probability advantage is at least the perturbed fraction minus
half the total allowance for off-diagonal leakage. This bound will be
averaged over all tuples of hidden shifts.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments Noise
open scoped Classical

namespace Coherent.Dense

variable {n t k : ℕ} {F : Finset (BooleanFunction n)} {f g : BooleanFunction n}
    {ε : ℝ} {E : Experiment n k}

def Realizes (E : Experiment n k) (F : Finset (BooleanFunction n)) (t : ℕ) :=
  ∀ x, E.accept x = (∑ u : F, (|bias u.val x|^t)^2)/2

theorem realize (ht : t ≤ k) (he : 0 ≤ ε) (hc : #F * ε ≤ 1)
    (h : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → |bias u v|^t ≤ ε) :
    ∃ E : Experiment n k, Realizes E F t := by
  let v := fun u : F => samples t u.val
  have hv : Frame v ε := by
    refine ⟨fun u => sample_unit _ _,fun u w hw => ?_,he,by simpa using hc⟩
    unfold v
    rw [norm_sample]
    exact h _ u.2 _ w.2 (fun hu => hw (Subtype.ext hu))
  obtain ⟨E,hE⟩ := (prepared ht).test (effect_symm v) hv.valid
  refine ⟨E,fun x => ?_⟩
  rw [hE,effect_eval]
  simp only [v,norm_sample]

theorem Realizes.reference (h : Realizes E F t) (hg : g ∈ F) : 1/2 ≤ E.accept g := by
  rw [h]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have he : (|bias g g|^t)^2 = 1 := by simp [bias_edits,edits]
  have hs := single_le_sum (f := fun u : F => (|bias u.val g|^t)^2)
    (fun _ _ => sq_nonneg _) (mem_univ (⟨g,hg⟩ : F))
  exact he.ge.trans hs

theorem diagonal (ht : 0 < t) (hm : 2*edits f g ≤ 2^n) :
    (|bias g f|^t)^2 ≤ 1 - 2*edits f g / (2:ℝ)^n := by
  have he : edits g f = edits f g := by simp [edits,ne_comm]
  have hh : 2*(edits f g:ℝ) / 2^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hm
  rw [bias_edits,he,abs_of_nonneg (sub_nonneg.mpr hh),← pow_mul]
  exact pow_le_of_le_one (sub_nonneg.mpr hh) (sub_le_self _ (by positivity)) (by positivity)

theorem Realizes.loss (h : Realizes E F t) (ht : 0 < t) (hg : g ∈ F)
    (hm : 2*edits f g ≤ 2^n) (hc : #F * ε^2 ≤ 1/(2:ℝ)^n)
    (ho : ∀ u ∈ F, u ≠ g → |bias u f|^t ≤ ε) :
    (2*edits f g - 1:ℝ) / (2 * 2^n) ≤ E.accept g - E.accept f := by
  let w : F := ⟨g,hg⟩
  have hh (u : F) : (|bias u.val f|^t)^2 ≤
      (if u = w then 1 - 2*(edits f g:ℝ)/2^n else 0) + ε^2 := by
    split_ifs with hi
    · subst u
      exact (diagonal ht hm).trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [zero_add]
    exact pow_le_pow_left₀ (by positivity) (ho _ u.2 (fun hu => hi (Subtype.ext hu))) _
  have hr := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ w),sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul] at hr
  apply le_trans _ (sub_le_sub_left (show E.accept f ≤
      (1 - 2*(edits f g:ℝ)/2^n + 1/2^n)/2 by
    rw [h]
    exact div_le_div_of_nonneg_right (hr.trans (by gcongr)) (by norm_num)) (E.accept g))
  have := h.reference hg
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ 2^n)]

end Coherent.Dense

end QGCT.Masking
