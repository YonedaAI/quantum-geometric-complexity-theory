module

public import QGCT.Rates.Approach
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The normalized distribution on the interleaved frequency axis
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter QGCT.Jets
open scoped Topology Classical

namespace QGCT.Rates


variable {p g : ℕ → ℝ} (D : ℕ)

def scale (D : ℕ) : ℝ := (D:ℝ)+1

theorem scale_pos : 0 < scale D := by unfold scale; positivity

def weights (p : ℕ → ℝ) (j : ℕ) := p (offset D j) / scale D

theorem layers {f : ℕ → ℝ} (hf : Summable f) :
    ∑' j, f j = ∑ a : Fin (D+1), ∑' k, f (index a k) := by
  have h := (code D).summable_iff.mpr hf
  rw [← (code D).tsum_eq f]
  exact h.tsum_prod.trans (tsum_fintype _)

theorem weight_nonneg (h : Law p g) (j : ℕ) : 0 ≤ weights D p j :=
  div_nonneg (h.nonnegative _) (scale_pos _).le

theorem weight_pos (hp : ∀ k, 0 < p k) (j : ℕ) : 0 < weights D p j :=
  div_pos (hp _) (scale_pos _)

theorem weight_sum (h : Law p g) : Summable (weights D p) := by
  rw [← (code D).summable_iff]
  apply (summable_prod_of_nonneg (fun _ => weight_nonneg D h _)).mpr
  refine ⟨fun a => ?_,(hasSum_fintype _).summable⟩
  simpa [Function.comp_def,weights,code] using h.fin.div_const (scale D)

theorem total (h : Law p g) : ∑' j, weights D p j = ∑' k, p k := by
  rw [layers D (weight_sum D h)]
  simp only [weights,offset_index,tsum_div_const,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  change scale D * _ = _
  rw [mul_div_cancel₀ _ (scale_pos _).ne']

theorem distribution (h : Law p g) : Law (weights D p) g :=
  ⟨h.toLadder,weight_nonneg D h,weight_sum D h,(total D h).le.trans h.cap⟩

end QGCT.Rates
