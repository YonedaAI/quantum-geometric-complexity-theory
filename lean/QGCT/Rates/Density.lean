module

public import QGCT.Rates.Read
public import QGCT.Jets.Recurrence

/-!
# Joint algebraic independence of the affine samples over constants
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter QGCT.Jets
open scoped Topology Classical

namespace QGCT.Rates


open MvPolynomial

variable {p g : ℕ → ℝ} (D : ℕ)

def dilate (q : MvPolynomial ℕ ℝ) := aeval (fun r => C (scale D) * X r) q

theorem rescale (q : MvPolynomial ℕ ℝ) (v : ℕ → ℝ) :
    eval (fun r => v r / scale D) (dilate D q) = eval v q := by
  have he := comp_aeval_apply (fun r => C (scale D) * X r) (aeval (fun r => v r / scale D)) q
  simpa only [dilate,aeval_eq_eval,map_mul,eval_C,eval_X,mul_div_cancel₀ _ (scale_pos D).ne'] using he

theorem constant_free (h : Law p g) (u : Primitive g) (hp : ∀ k, 0 < p k)
    (q : MvPolynomial ℕ ℝ)
    (hz : ∀ᶠ n in atTop, eval (block D (moments p g) n) q = 0) : q = 0 := by
  have he : dilate D q = 0 := by
    apply (distribution D h).axis_zero (axis D h.toLadder u)
      (weight_pos D hp) (spanning D h.mono.injective)
    filter_upwards [hz] with n hn
    rw [show snapshot (weights D p) g (axis D h.toLadder u) n =
        fun r => block D (moments p g) n r / scale D from funext (read D h u n),
      rescale,hn]
  exact MvPolynomial.funext fun v => by rw [← rescale D q v,he,map_zero,map_zero]

theorem after_zero (h : Law p g) (u : Primitive (fun k => g (k+1)))
    (hp : ∀ k, 0 < p k) (h0 : g 0 = 0) (q : MvPolynomial ℕ ℝ)
    (hz : ∀ᶠ n in atTop, eval (block D (moments p g) n) q = 0) : q = 0 := by
  apply constant_free D h.drop_zero u (fun k => hp (k+1))
  filter_upwards [hz,eventually_gt_atTop 0] with n hn hn'
  have he : block D (moments (fun k => p (k+1)) (fun k => g (k+1))) n =
      block D (moments p g) n := by
    funext r
    let t := ((rate D r).val+1)*n+offset D r
    have ht : t ≠ 0 := by unfold t; positivity
    have hs := (h.moment_sum t).summable.tsum_eq_zero_add
    simp only [block,moments]
    simpa only [h0,zero_pow ht,mul_zero,zero_add] using hs.symm
  rwa [he]

end QGCT.Rates
