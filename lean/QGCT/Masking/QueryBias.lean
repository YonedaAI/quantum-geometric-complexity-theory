module

public import QGCT.Masking.QueryAverage

/-!
# A quadratic bound on averaged query bias

For an involutory family with one-query budget b, the signed bias of
a fixed effect summed over the family has absolute value at most 4 t² b.
The order of summation and absolute value is essential.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype I]
    {O : I → H ≃ₗᵢ[ℂ] H} {b : ℝ} {A : Module.End ℂ H}

theorem aggregate (ho : ∀ i, Function.Involutive (O i))
    (hb : QueryBudget (ident H) O (fun _ => 1) b) (hb' : 0 ≤ b)
    (x : H) (hx : ‖x‖ = 1) (U : ℕ → H ≃ₗᵢ[ℂ] H) (t : ℕ) :
    ‖∑ i, (queryRun x U (ident H) t - queryRun x U (O i) t)‖ ≤ 2*(t:ℝ)^2*b := by
  induction t with
  | zero => simp [queryRun]
  | succ t ih =>
    let v := queryRun x U (ident H) t
    let y (i : I) := queryRun x U (O i) t
    have hy : ∑ i, ‖v - y i‖ ^ 2 ≤ 4 * (t:ℝ)^2 * b := by
      simpa only [one_mul] using query_distance_bound x hx U (ident H) O (fun _ => 1)
        (fun _ => zero_le_one) b hb t
    have he : ∑ i, (queryRun x U (ident H) (t+1) - queryRun x U (O i) (t+1)) =
        U t ((∑ i, (v-y i)) + ∑ i, (y i-O i (y i))) := by
      rw [← sum_add_distrib,map_sum]
      apply sum_congr rfl
      intro i _
      change U t v - U t (O i (y i)) = _
      rw [sub_add_sub_cancel,map_sub]
    rw [he,LinearIsometryEquiv.norm_map]
    apply (norm_add_le _ _).trans
    have hv : ‖v‖ = 1 := (queryRun_norm ..).trans hx
    exact (add_le_add ih (disturbance ho hb hb' v hv y t hy)).trans_eq (by push_cast; ring)

theorem prob_tangent (hs : A.IsSymmetric) (hA : IsEffect A) (v y : H) :
    prob A v - prob A y ≤ 2 * (inner ℂ (A v) (v-y)).re := by
  have hp := (hA (v-y)).1
  have he : (inner ℂ y (A v)).re = (inner ℂ (A v) y).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  simp only [prob,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,
    he,hs v v,hs v y] at hp ⊢
  linarith

theorem total_tangent (hs : A.IsSymmetric) (hA : IsEffect A) (v : H) (hv : ‖v‖ = 1)
    (y : I → H) : ∑ i, (prob A v - prob A (y i)) ≤ 2 * ‖∑ i, (v-y i)‖ := by
  apply (sum_le_sum (fun i _ => prob_tangent hs hA v (y i))).trans
  rw [← mul_sum,← Complex.re_sum,← inner_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := contraction_of_symmetric hs (fun z =>
    ⟨(neg_nonpos.mpr (sq_nonneg _)).trans (hA z).1,(hA z).2⟩) v
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hh.trans_eq hv)))

theorem bias (ho : ∀ i, Function.Involutive (O i))
    (hb : QueryBudget (ident H) O (fun _ => 1) b) (hb' : 0 ≤ b)
    (x : H) (hx : ‖x‖ = 1) (U : ℕ → H ≃ₗᵢ[ℂ] H) (t : ℕ)
    (hs : A.IsSymmetric) (hA : IsEffect A) :
    |∑ i, (prob A (queryRun x U (ident H) t) - prob A (queryRun x U (O i) t))| ≤
      4 * (t:ℝ)^2 * b := by
  let v := queryRun x U (ident H) t
  let y (i : I) := queryRun x U (O i) t
  have hv : ‖v‖ = 1 := (queryRun_norm ..).trans hx
  have hy (i : I) : ‖y i‖ = 1 := (queryRun_norm ..).trans hx
  have hh (B : Module.End ℂ H) (hs : B.IsSymmetric) (hB : IsEffect B) :
      ∑ i, (prob B v - prob B (y i)) ≤ 4 * (t:ℝ)^2 * b :=
    (total_tangent hs hB v hv y).trans
      ((mul_le_mul_of_nonneg_left (aggregate ho hb hb' x hx U t) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (by ring))
  refine abs_le.mpr ⟨?_,hh A hs hA⟩
  rw [neg_le,← sum_neg_distrib]
  apply le_trans _ (hh (1-A) (LinearMap.IsSymmetric.one.sub hs) hA.compl)
  apply sum_le_sum
  intro i _
  change -(prob A v - prob A (y i)) ≤ _
  rw [prob_compl,prob_compl,hv,hy]
  linarith

end Coherent

end QGCT.Masking
