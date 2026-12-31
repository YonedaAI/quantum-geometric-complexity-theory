module

public import QGCT.Intersection.Coincidence
public import QGCT.Transfer.Projectors

/-!
# Intersections and leakage for families of transversals
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

open Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {P Q D M S : End 𝕜 H} {δ η : ℝ}

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I]

variable [DecidableEq J]

def graph (x : I → J) : Set (I × J) := {z | x z.1 = z.2}

omit [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I] [DecidableEq J] in
theorem graph_pin (i : I) (a : J) {x : I → J} (h : a ≠ x i) :
    graph x ∩ {(i,a)} = ∅ := by
  ext z
  simp only [Set.mem_inter_iff,Set.mem_singleton_iff,Set.notMem_empty,iff_false]
  rintro ⟨hz,rfl⟩
  exact h hz.symm

omit [Fintype J] [Nonempty J] [DecidableEq I] in
theorem graph_empty {x y : I → J} (h : agree x y < 1) :
    graph x ∩ graph y = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro z ⟨hx,hy⟩
  change x z.1 = z.2 at hx
  change y z.1 = z.2 at hy
  exact h.not_ge (agree_ge (hx.trans hy.symm))

omit [Fintype J] [Nonempty J] in
theorem graph_single {x y : I → J} (i : I) (a : J) (h : agree x y < 1) :
    graph (Function.update x i a) ∩ graph (Function.update y i a) = {(i,a)} := by
  ext ⟨j,b⟩
  by_cases he : j = i
  · simp [graph, he, eq_comm]
  simp only [graph,Set.mem_inter_iff,Set.mem_ofPred_eq,Function.update_of_ne he,
    Set.mem_singleton_iff,Prod.mk.injEq,he,false_and,iff_false]
  exact fun hv => h.not_ge (agree_ge (hv.1.trans hv.2.symm))

variable (L : ProjectiveLift (I × J) 𝕜 H δ)

omit [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I] [DecidableEq J] in
theorem miss (h0 : L.obs ∅ = 0) {A B : Set (I × J)} (h : A ∩ B = ∅) (w : H) :
    ‖L.obs A (L.obs B w)‖ ≤ δ * ‖w‖ := by
  simpa only [h,h0,LinearMap.zero_apply,zero_sub,norm_neg] using L.defect A B w

omit [Fintype J] [Nonempty J] [DecidableEq I] in
theorem leakage (h0 : L.obs ∅ = 0) (x y : I → J) (w : H) :
    ‖L.obs (graph x) (L.obs (graph y) w)‖ ≤ (δ+agree x y)*‖w‖ := by
  rcases lt_or_ge (agree x y) 1 with h|h
  · exact (miss L h0 (graph_empty h) w).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (agree_pos x y)) (norm_nonneg _))
  exact (Angles.contract (L.project _) _).trans ((Angles.contract (L.project _) _).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by linarith [L.nonneg])))

omit [Fintype J] [Nonempty J] in
theorem pinned_leakage (i : I) (a : J) (x y : I → J) (w : H) :
    ‖L.obs {(i,a)} w - L.obs (graph (Function.update x i a))
      (L.obs (graph (Function.update y i a)) w)‖ ≤ (δ+2*agree x y)*‖w‖ := by
  rcases lt_or_ge (agree x y) 1 with h|h
  · rw [← graph_single i a h]
    exact (L.defect _ _ w).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) (agree_pos x y))) (norm_nonneg _))
  refine (norm_sub_le _ _).trans ((add_le_add (Angles.contract (L.project _) _)
    ((Angles.contract (L.project _) _).trans (Angles.contract (L.project _) _))).trans ?_)
  nlinarith [L.nonneg,norm_nonneg w]
end QGCT.Intersection
