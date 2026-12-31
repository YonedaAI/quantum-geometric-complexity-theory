module

public import QGCT.Masking.QueryRidgeRealization

/-!
# A uniform detector paying only squared leakage

For all rows of a given sparse edit, regularized membership compares
the loss on the diagonal with the total squared off-diagonal
correlation. The estimate remains valid without any frame bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Quantum Noise
open scoped Classical

namespace Coherent.Dense.Ridge

open Quadratic (Sparse)
open Cycles (observed row)

variable {n d t c : ℕ} {E : Experiment n t} {F : Finset (BooleanFunction n)}
    {g f : BooleanFunction n} {R ε : ℝ}

def Realizes (E : Experiment n t) (F : Finset (BooleanFunction n)) :=
  (∀ g ∈ F, 1/2 ≤ E.accept g) ∧
  ∀ f, 4*E.accept f ≤ 1 + ∑ u : F, (|bias u.val f|^t)^2

theorem realize (t : ℕ) (F : Finset (BooleanFunction n)) :
    ∃ E : Experiment n t, Sparse E (n*t+2) (fun _ => 0) ∧ Realizes E F := by
  let v := fun u : F => samples t u.val
  have hh : Fintype.card (Tuples n t) ≤ 2^(n*t) := by
    simp [Tuples,BitString,pow_mul]
  obtain ⟨E,he,hh⟩ := realizes (mask (n := n) (t := t)) mask_size hh
    (Free.test_symm v zero_lt_one) (Free.test_valid v zero_lt_one)
  refine ⟨E,he,⟨fun g hg => ?_,fun f => ?_⟩⟩
  · rw [hh]
    exact member v ⟨g,hg⟩ (sample_unit ..)
  rw [hh]
  change 4 * prob (effect v) (samples t f) ≤ _
  simpa only [v,sample_unit,norm_sample,one_pow] using tangent v (samples t f)

theorem Realizes.loss (h : Realizes E F) (ht : 0 < t) (hg : g ∈ F)
    (hm : 2*edits f g ≤ 2^n) (ho : ∀ u ∈ F, u ≠ g → |bias u f|^t ≤ ε) :
    2*(edits f g:ℝ)/2^n ≤ 4*(E.accept g-E.accept f) + #F * ε^2 := by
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
  linarith only [hr,h.1 _ hg,h.2 f]

theorem uniform (hc : 0 < c) (ht : 0 < t) (hg : Oscillation.Good d g)
    (hd : 2*c ≤ d) (hr : 2*c*R ≤ 2^n) (he : (edits f g:ℝ) ≤ R)
    (h : Realizes E (catalogue g c)) :
    2*(edits f g:ℝ)/2^n ≤ 4*distance E c g f +
      ((2:ℝ)^n)^c * (amplitude n d R/2^n)^(2*t) := by
  let α := amplitude n d R / 2^n
  let M := ((2:ℝ)^n)^c
  have hM : 0 < M := by unfold M; positivity
  have hm : 2*c*edits f g ≤ 2^n := by
    exact_mod_cast (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2*c)).trans hr
  have hl (a : Tuples n c) : 2*(edits (row f c a) (row g c a):ℝ)/2^n ≤
      4*(E.accept (row g c a) - E.accept (row f c a)) + M * α^(2*t) := by
    have hu : 2*edits (row f c a) (row g c a) ≤ 2^n := by
      rw [mul_assoc] at hm
      exact (Nat.mul_le_mul_left _ (row_edits f g a)).trans hm
    apply (h.loss (ε := α^t) ht (catalogued g a) hu
      (fun _ hx hh => pow_le_pow_left₀ (abs_nonneg _) (perturb hg hd he hx a hh) _)).trans
    rw [mul_comm 2 t,pow_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by unfold M; exact_mod_cast card g c) (sq_nonneg _)) _
  have hh := sum_le_sum (s := univ) fun a _ => hl a
  rw [← sum_div,← mul_sum,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,show (Fintype.card (Tuples n c):ℝ) = M by simp [Tuples,BitString,M]] at hh
  have ha := mean_edits (f := f) (g := g) hc
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 2 hc)).trans hm)
  apply le_of_mul_le_mul_left _ hM
  have hu := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : (0:ℝ) ≤ 2^n)).trans hh
  rw [distance,mul_add,← mul_div_assoc,← mul_assoc M 4,mul_comm M 4,mul_assoc 4 M,
    mul_div_cancel₀ _ hM.ne']
  unfold observed
  rw [mul_left_comm,show ((2:ℝ)^n)^c = M from rfl]
  exact hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) _)

end Coherent.Dense.Ridge

end QGCT.Masking
