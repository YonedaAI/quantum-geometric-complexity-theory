module

public import QGCT.Masking.QuerySphere

/-!
# Finite families of quantum tests against a small comparison class

Every test can use a different workspace, query budget and positive
required gap. The test witnessing the distinction may depend on the
competing table. Their sum of squared query counts divided by the
required gaps must already pay for an entire Hamming sphere.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise

namespace Coherent

variable {n m : ℕ} {I : Type*}

/-- A finite list of independent specifications of binary experiments. -/
structure Panel (n : ℕ) (I : Type*) where
  queries : I → ℕ
  test : ∀ i, Experiment n (queries i)
  gap : I → ℝ
  positive : ∀ i, 0 < gap i

namespace Panel

variable [Fintype I] (P : Panel n I) {g : BooleanFunction n} {C : Set (BooleanFunction n)}

def budget : ℝ := ∑ i, (P.queries i:ℝ)^2 / P.gap i

def score (g f : BooleanFunction n) : ℝ :=
  ∑ i, |(P.test i).accept g - (P.test i).accept f| / P.gap i

theorem nonneg (g f : BooleanFunction n) : 0 ≤ P.score g f :=
  sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (P.positive i).le

theorem total_score (g : BooleanFunction n) (hm : 0 < m) :
    2^n * (∑ f ∈ sphere g m, P.score g f) ≤
      8 * m * ((2^n).choose m : ℝ) * P.budget := by
  unfold score budget
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_div,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (P.positive i).le
  exact ((P.test i).sphere_bound g hm).trans_eq (by ring)

/-- At least one experiment witnesses the requested gap. -/
def detects (g f : BooleanFunction n) : Prop :=
  ∃ i, P.gap i ≤ |(P.test i).accept g - (P.test i).accept f|

theorem detects_score {g f : BooleanFunction n} (h : P.detects g f) : 1 ≤ P.score g f := by
  obtain ⟨i,hi⟩ := h
  exact ((one_le_div (P.positive i)).mpr hi).trans
    (single_le_sum (f := fun j => |(P.test j).accept g - (P.test j).accept f| / P.gap j)
      (fun j _ => div_nonneg (abs_nonneg _) (P.positive j).le) (mem_univ i))

/-- The full finite inequality. The hypothesis only concerns tables
at exactly the stated distance. -/
theorem lower (hm : 0 < m)
    (h : ∀ f, edits f g = m → f ∉ C → P.detects g f) :
    2^n * (((2^n).choose m : ℝ) - (C.ncard:ℝ)) ≤
      8 * m * ((2^n).choose m : ℝ) * P.budget := by
  classical
  apply le_trans _ (P.total_score g hm)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let F := sphere g m \ C.toFinset
  have hh : ((2^n).choose m : ℝ) ≤ #F + (C.ncard:ℝ) := by
    rw [← sphere_card g m,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Set.toFinset_card]
    exact_mod_cast (card_le_card_sdiff_add_card (s := sphere g m) (t := C.toFinset))
  apply (sub_le_iff_le_add.mpr hh).trans
  rw [show (#F:ℝ) = ∑ _ ∈ F, (1:ℝ) by simp]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := C.toFinset))
    (fun f _ _ => P.nonneg g f))
  apply sum_le_sum
  intro f hf
  obtain ⟨hs,hc⟩ := mem_sdiff.mp hf
  exact P.detects_score (h f (mem_filter.mp hs).2 (by simpa using hc))

theorem half (hm : 0 < m) (hl : 0 < (2^n).choose m)
    (hc : 2*C.ncard ≤ (2^n).choose m)
    (h : ∀ f, edits f g = m → f ∉ C → P.detects g f) :
    (2:ℝ)^n ≤ 16 * m * P.budget := by
  have hh := P.lower hm h
  have ha : (2:ℝ)*C.ncard ≤ (2^n).choose m := by exact_mod_cast hc
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hl : (0:ℝ) < (2^n).choose m)
  linarith only [hh,mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 2^n)]

end Panel
end Coherent

end QGCT.Masking
