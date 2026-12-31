module

public import QGCT.Intersection.Layer

/-!
# Direct sums of independent measurement layers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

abbrev Stack (H : Type*) [NormedAddCommGroup H] (d : ℕ) :=
  PiLp 2 (fun _ : Fin d => H)

namespace Family

variable (f : Family X H) {r : Set X → ℕ}

def stack (r : Set X → ℕ) (A : Set X) : End ℝ (Stack H (r Set.univ)) where
  toFun x := WithLp.toLp 2 (fun i => f.layer r A i (x i))
  map_add' x y := by ext i; exact map_add _ _ _
  map_smul' c x := by ext i; exact map_smul _ _ _

theorem stack_apply (A : Set X) (x : Stack H (r Set.univ)) (i : Fin (r Set.univ)) :
    f.stack r A x i = f.layer r A i (x i) := rfl

theorem stack_proj (A : Set X) : (f.stack r A).IsSymmetricProjection := by
  constructor
  · change f.stack r A * f.stack r A = f.stack r A
    ext x i
    exact DFunLike.congr_fun (f.project (r := r) A i).isIdempotentElem (x i)
  · intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact sum_congr rfl fun i _ => (f.project (r := r) A i).isSymmetric (x i) (y i)

def lift (hr : Monotone r) : ProjectiveLift X ℝ (Stack H (r Set.univ)) sharp where
  obs := f.stack r
  project := f.stack_proj
  nonneg := sharp_pos.le
  defect A B x := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg sharp_pos.le (norm_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2 _ x, mul_sum]
    exact sum_le_sum fun i _ => f.defect hr A B i (x i)

end Family
end QGCT.Intersection
