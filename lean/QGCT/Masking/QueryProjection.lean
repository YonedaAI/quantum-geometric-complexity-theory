module

public import QGCT.Masking.QueryAmplitude

/-!
# Uniform projection in the success branch

Read the flag and project the entire sample index register onto its
uniform ray. The operation is one orthogonal projection in the query
space.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent.Amplifier

open QGCT.Moments

variable {n : ℕ} {V : Type*} [Fintype V]

def ray (n : ℕ) (V : Type*) [Fintype V] : Module.End ℂ (Flagged n V) where
  toFun x := WithLp.toLp 2 fun i => if i.1.2.2 then 0 else
    (∑ v, x ((i.1.1,(v,false)),i.2)) / Fintype.card V
  map_add' x y := by
    apply PiLp.ext
    rintro ⟨⟨a,v,b⟩,c⟩
    cases b <;> simp [sum_add_distrib,add_div]
  map_smul' c x := by
    apply PiLp.ext
    rintro ⟨⟨a,v,b⟩,d⟩
    cases b <;> simp [← mul_sum,mul_div_assoc]

theorem ray_apply (x : Flagged n V) (a : BitString n) (v : V) (b c : Bool) :
    ray n V x ((a,(v,b)),c) = if b then 0 else
      (∑ u, x ((a,(u,false)),c)) / Fintype.card V := rfl

theorem ray_projection (n : ℕ) (V : Type*) [Fintype V] [Nonempty V] :
    (ray n V).IsSymmetricProjection := by
  constructor
  · change ray n V * ray n V = ray n V
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    rintro ⟨⟨a,v,b⟩,c⟩
    have h : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    cases b <;> simp [mul_apply_eq_comp,ray_apply,h]
  · intro x y
    simp only [PiLp.inner_apply,Fintype.sum_prod_type_right]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro b _
    rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun v a =>
      inner ℂ (x ((a,(v,b)),c)) (ray n V y ((a,(v,b)),c)))]
    apply sum_congr rfl
    intro a _
    cases b <;> simp [ray_apply,RCLike.inner_apply,← sum_mul,← mul_sum]
    ring

theorem ray_effect (n : ℕ) (V : Type*) [Fintype V] [Nonempty V] : IsEffect (ray n V) := by
  intro x
  let P := ray n V
  have h := ray_projection n V
  rw [projection_prob h]
  refine ⟨sq_nonneg _,?_⟩
  have he := h.isSymmetric x (P x)
  rw [show ray n V (P x) = P x from DFunLike.congr_fun h.isIdempotentElem x] at he
  have hl := norm_inner_le_norm x (P x) (𝕜 := ℂ)
  rw [← he] at hl
  change ‖inner ℂ (P x) (P x)‖ ≤ _ at hl
  rw [← inner_self_re_eq_norm,inner_self_eq_norm_sq] at hl
  change ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2
  nlinarith [sq_nonneg (‖x‖ - ‖P x‖)]

end Coherent.Amplifier

end QGCT.Masking
