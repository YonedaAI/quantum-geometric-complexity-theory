module

public import QGCT.Rates.Weights

/-!
# The interleaved observation is the original moment read at every affine time
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter QGCT.Jets
open scoped Topology Classical

namespace QGCT.Rates


open Real

variable {p g : ℕ → ℝ} (D : ℕ) (h : Law p g) (u : Primitive g)

def entry {p g : ℕ → ℝ} (D n r j : ℕ) :=
  (weights D p j * direction D g j r) * modes D g j ^ n

include h u in
theorem summable_entry (n r : ℕ) : Summable (entry (p := p) (g := g) D n r) := by
  apply (weight_sum D h).of_norm_bounded
  intro j
  have hb : ‖modes D g j ^ n‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg (mode_pos D u j).le _)]
    exact pow_le_one₀ (mode_pos D u j).le (mode_lt D h.toLadder j).le
  exact (distribution D h).bounded (axis D h.toLadder u) r j hb

theorem filtered (n r : ℕ) (a : Fin (D+1)) (k : ℕ) :
    entry (p := p) (g := g) D n r (index a k) =
    if a = rate D r then
      p k * g k ^ (((rate D r).val+1)*n+offset D r) / scale D else 0 := by
  by_cases he : a = rate D r
  · subst a
    simp only [entry,weights,direction,modes,rate_index,offset_index,ite_true,pow_add,pow_mul]
    ring
  simp [entry,direction,he,Ne.symm he]

theorem read (n r : ℕ) :
    snapshot (weights D p) g (axis D h.toLadder u) n r =
      block D (moments p g) n r / scale D := by
  have he (j) : exp (-(axis D h.toLadder u).freq j) = modes D g j := by
    change exp (- -log (modes D g j)) = _
    rw [neg_neg,exp_log (mode_pos D u j)]
  simp only [snapshot,samples,he]
  change (∑' j, entry (p := p) (g := g) D n r j) = _
  rw [layers D (summable_entry D h u n r),Finset.sum_eq_single (rate D r)]
  · simp only [filtered,ite_true,tsum_div_const]
    rfl
  · intro a _ ha
    simp [filtered,ha]
  simp

end QGCT.Rates
