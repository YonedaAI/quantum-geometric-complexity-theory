module

public import QGCT.Contrast.DualRows

/-!
# When two linear measurements are maximized by the same free frames
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {n : ℕ} {x y : Fin n → H} {D E : Board n} {b : ℝ}

theorem row_scale (h : Supports D x y b) (hb : 0 < b)
    (hx : ∀ i, ‖x i‖^2 = b) (hy : ∀ j, ‖y j‖^2 = b) (i : Fin n) :
    ∃ a : ℝ, (∑ j, D i j • y j) = a • x i := ⟨_,h.normal hx hy hb i⟩

theorem proportional (h : Supports D x y b) (g : Supports E x y b) (hb : 0 < b)
    (hx : ∀ i, ‖x i‖^2 = b) (hy : ∀ j, ‖y j‖^2 = b) (hf : Free y)
    (he : ∀ i j, E i j ≠ 0) (i : Fin n) :
    ∃ p : ℝ, ∀ j, D i j = p * E i j := by
  obtain ⟨a,ha⟩ := row_scale h hb hx hy i
  obtain ⟨c,hc⟩ := row_scale g hb hx hy i
  have hp : c ≠ 0 := by
    intro h0
    have hh : (∑ j, E i j • y j) = ∑ j, (0:ℝ) • y j := by rw [hc,h0];simp
    exact he i i (congrFun (hf.equal hh) i)
  have hh : (∑ j, D i j • y j) = ∑ j, (a/c * E i j) • y j := by
    simp only [mul_smul]
    rw [← smul_sum, hc, ha, smul_smul, div_mul_cancel₀ _ hp]
  exact ⟨a/c,congrFun (hf.equal hh)⟩

theorem rigid [NeZero n] (h : Supports D x y b) (g : Supports E x y b) (hb : 0 < b)
    (hx : ∀ i, ‖x i‖^2 = b) (hy : ∀ j, ‖y j‖^2 = b)
    (hf : Free x) (hg : Free y) (he : ∀ i j, E i j ≠ 0) :
    ∃ p : ℝ, ∀ i j, D i j = p * E i j := by
  obtain ⟨p,hp⟩ := proportional h.transpose g.transpose hb hy hx hf (fun i j => he j i) 0
  refine ⟨p, fun i j => ?_⟩
  obtain ⟨q,hq⟩ := proportional h g hb hx hy hg he i
  have hh : q = p := mul_right_cancel₀ (he i 0) ((hq 0).symm.trans (hp i))
  rw [←hh,hq]
end QGCT.Contrast
