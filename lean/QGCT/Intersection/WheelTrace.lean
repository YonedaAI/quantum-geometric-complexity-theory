module

public import QGCT.Intersection.Wheel

/-!
# Two rank scales in the ternary experiment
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

variable {I : Type*} [Fintype I] [DecidableEq I]

namespace Wheel

variable [FiniteDimensional 𝕜 H] (L : ProjectiveLift (I × Fin 3) 𝕜 H δ) {c K r : ℝ}

def tip := 𝔼 w, ∑ i, score (A L w) (C L w) i
def edge := 𝔼 w, ∑ i, score (A L w) (B L w) i

theorem tip_bound (hz : L.obs ∅ = 0) (hf : ∀ w, tr (sample L w) = K)
    (hc : ∀ i a, tr (cell L i a) = c) (hr : 0 ≤ r) :
    r * tip L ≤ (Fintype.card I:ℝ)*((r*δ^2+1)*c)+r^2*K := by
  rw [tip,Finset.mul_expect]
  refine le_trans ?_ (Fintype.expect_const _ (ι:=I → Fin 3)).le
  apply expect_le_expect
  intro w _
  refine switch_sum (A L w) (C L w) (fun x => L.project _) (fun i b => L.project _)
    (fun x => hf _) (fun i b => hc i _) hr ?_
  intro i b x
  have hp := disjoint_trace (L.project _) (L.project _) (miss L hz (flipped_point w i b x))
  exact hp.trans_eq (congrArg (δ^2 * ·) (hc i _))

theorem edge_bound (hz : L.obs ∅ = 0) (hf : ∀ w, tr (sample L w) = K) (hr : 0 ≤ r) :
    r * edge L ≤ (Fintype.card I:ℝ)*((r*δ^2+1)*K)+r^2*K := by
  rw [edge,Finset.mul_expect]
  refine le_trans ?_ (Fintype.expect_const _ (ι:=I → Fin 3)).le
  apply expect_le_expect
  intro w _
  refine switch_sum (A L w) (B L w) (fun x => L.project _) (fun i b => L.project _)
    (fun x => hf _) (fun i b => hf _) hr ?_
  intro i b x
  have hp := disjoint_trace (L.project _) (L.project _) (miss L hz (flipped w i b x))
  exact hp.trans_eq (congrArg (δ^2 * ·) (hf _))

theorem essential (hδ : δ ≤ sharp) (hc : ∀ i a, tr (cell L i a) = c) :
    (Fintype.card I:ℝ)*(5*sharp^2*c) ≤ 4*tip L + edge L := by
  have he (w : I → Fin 3) := sum_le_sum (s:=univ) fun i _ =>
    local_score L w i hδ (fun v => hc i _)
  have h := expect_le_expect (s:=univ) fun w _ => he w
  have ha : (𝔼 w, ∑ i, side L w i) = tip L := by
    rw [tip,expect_sum_comm,expect_sum_comm]
    exact sum_congr rfl fun i _ => interchange L i
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    expect_add_distrib,← Finset.mul_expect,Fintype.expect_const,ha] at h
  unfold tip edge at *
  linarith only [h]

theorem two_scales (hz : L.obs ∅ = 0) (hf : ∀ w, tr (sample L w) = K)
    (hc : ∀ i a, tr (cell L i a) = c) (hr : 0 ≤ r) (hδ : δ ≤ sharp) :
    r*(Fintype.card I:ℝ)*(5*sharp^2*c - δ^2*(4*c+K)) ≤
      (Fintype.card I:ℝ)*(4*c+K) + 5*r^2*K := by
  linarith only [mul_le_mul_of_nonneg_left (essential L hδ hc) hr,
    tip_bound L hz hf hc hr,edge_bound L hz hf hr]

end Wheel
end QGCT.Intersection
