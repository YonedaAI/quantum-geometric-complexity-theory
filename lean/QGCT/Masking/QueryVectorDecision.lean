module

public import QGCT.Masking.QueryVectorUnrestricted

/-!
# Adaptive transcript variation is linear in the path length
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

open Cycles (Policy)

variable (R : Reader (BitString m) n j c) (P : Policy m d)

variable {χ : BitString d → ℝ}

def score (χ : BitString d → ℝ) (f : BooleanFunction m) := ∑ y, χ y * path P y f

theorem score_path (χ : BitString d → ℝ) {y : BitString d} {f : BooleanFunction m}
    (hy : P.consistent f y) : score P χ f = χ y := by
  rw [score,sum_eq_single_of_mem y (mem_univ _)]
  · rw [path,ite_eq_left hy,mul_one]
  intro z _ hz
  rw [path,ite_eq_right (fun h => hz ((P.path f).unique h hy)),mul_zero]

theorem score_abs (hχ : ∀ y, |χ y| ≤ 1) (f : BooleanFunction m) : |score P χ f| ≤ 1 := by
  obtain ⟨y,hy,_⟩ := P.path f
  rw [score_path P χ hy]
  exact hχ _

theorem decision_variation (hχ : ∀ y, |χ y| ≤ 1) (p : ℕ) (k : ℕ)
    (hk : ∀ y, #(univ.image (P.addr y)) ≤ k) :
    Variation p (score P χ) (2*k) := by
  intro L f U V hU hV
  obtain ⟨y,hy,_⟩ := P.path f
  let S := (univ.image (P.addr y)).image L
  have he (a : BitString p) :
      |score P χ (U a) - score P χ (V a)| ≤ if a∈S then (2:ℝ) else 0 := by
    by_cases ha : a∈S
    · rw [ite_eq_left ha]
      exact (abs_sub ..).trans ((add_le_add (score_abs P hχ _) (score_abs P hχ _)).trans
        (by norm_num))
    have hh {W : BitString p → BooleanFunction m} (hw : Disjoint L f W) :
        P.consistent (W a) y := by
      intro i
      have hn : a ≠ L (P.addr y i) := by
        rintro rfl
        exact ha (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i)))
      exact (hw _ _ hn).trans (hy i)
    rw [ite_eq_right ha,score_path P χ (hh hU),score_path P χ (hh hV),sub_self,abs_zero]
  rw [← sum_sub_distrib]
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => he a)).trans
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_image_le.trans (hk y))) (by norm_num)

theorem score_sum (χ : BitString d → ℝ) (F : BitString n → BitString j) :
    R.observed F (score P χ) = ∑ y, χ y * R.observed F (path P y) := by
  simp only [Reader.observed,score,mul_sum]
  exact sum_comm

theorem score_tv (F G : BitString n → BitString j) :
    ∃ χ, (∀ y, |χ y| ≤ 1) ∧ 2*tv R P F G =
      |R.observed F (score P χ) - R.observed G (score P χ)| / (2^n)^c := by
  let a (y) := R.observed F (path P y) - R.observed G (path P y)
  let χ (y) : ℝ := if 0≤a y then 1 else -1
  have hh (y) : χ y * a y = |a y| := by
    unfold χ
    split <;> rename_i h
    · rw [abs_of_nonneg h,one_mul]
    rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  refine ⟨χ,fun y => by unfold χ;split <;> norm_num,?_⟩
  rw [score_sum,score_sum,← sum_sub_distrib,tv]
  simp only [← mul_sub]
  change 2*((∑ y, |a y|)/(2*((2:ℝ)^n)^c)) = |∑ y, χ y*a y| / (2^n)^c
  simp only [hh,abs_of_nonneg (sum_nonneg fun i _ => abs_nonneg (a i))]
  field_simp

theorem adaptive (J : Encoder n j) (U V : Payload j)
    (R : Reader (BitString m) (n+(j+p)) j c)
    (hk : ∀ y, #(univ.image (P.addr y)) ≤ k) :
    tv R P ((J.extend p).write U) ((J.extend p).write V) ≤ c*(k:ℝ)/2^p := by
  obtain ⟨χ,hχ,h⟩ := score_tv R P ((J.extend p).write U) ((J.extend p).write V)
  have hh := guard J U V (decision_variation P hχ p k hk) R
  rw [← h] at hh
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp (hh.trans_eq (by ring))

theorem adaptive_calls (J : Encoder n j) (U V : Payload j)
    (R : Reader (BitString m) (n+(j+p)) j c) :
    tv R P ((J.extend p).write U) ((J.extend p).write V) ≤ c*(d:ℝ)/2^p :=
  adaptive P J U V R (fun _ => card_image_le.trans (by simp))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
