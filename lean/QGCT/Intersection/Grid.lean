module

public import QGCT.Intersection.Disjoint
public import QGCT.Intersection.Transversal
public import QGCT.Intersection.Pin

/-!
# Sampling inequalities for ranks on a rectangular grid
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

variable [DecidableEq J] [FiniteDimensional 𝕜 H] (L : ProjectiveLift (I × J) 𝕜 H δ)

abbrev sample (x : I → J) := L.obs (graph x)
abbrev cell (i : I) (a : J) := L.obs {(i,a)}

theorem overlap (h0 : L.obs ∅ = 0) (i : I) (a : J) :
    tr (bary (sample L) * cell L i a) ≤
      (δ^2 + 1/(Fintype.card J : ℝ))*tr (cell L i a) := by
  have hu (x : I → J) :
      tr (sample L x * cell L i a) ≤ (δ^2 + hit a (x i))*tr (cell L i a) := by
    by_cases he : a = x i
    · rw [hit, ite_eq_left he]
      exact (tr_overlap_le (L.project _) (L.project _)).trans
        (le_mul_of_one_le_left (tr_nonneg (L.project _)) (by nlinarith))
    rw [hit, ite_eq_right he,add_zero]
    exact disjoint_trace (L.project _) (L.project _) (miss L h0 (graph_pin i a he))
  have hv := Finset.expect_le_expect (s:=univ) fun x _ => hu x
  rw [← Finset.expect_mul,expect_add_distrib,one_hit,Fintype.expect_const] at hv
  rwa [bary_left,tr_bary]

theorem incident (h0 : L.obs ∅ = 0) (i : I) (a : J) :
    cross (cell L i a) (bary (sample L)) (bary (sample L)) ≤
      δ*tr (bary (sample L) * cell L i a) +
      ((Fintype.card I : ℝ)/Fintype.card J)*tr (cell L i a) := by
  have ha := mean_cross (p:=sample L) (D:=cell L i a) (fun _ => L.project _) (L.project _)
    L.nonneg agree_pos (leakage L h0)
  rwa [agree_mean] at ha

theorem conditional (i : I) (a : J) :
    (4*(1-δ)-δ^4)*tr (cell L i a) ≤
      (4-3*δ-2*δ^2)*tr (pinned (sample L) i a * cell L i a) +
      cross (cell L i a) (pinned (sample L) i a) (pinned (sample L) i a) +
        8*((Fintype.card I : ℝ)/Fintype.card J)*tr (cell L i a) := by
  have ha := paired_bound (p:=fun x => sample L (Function.update x i a)) (D:=cell L i a)
    (fun _ => L.project _) (L.project _) L.nonneg agree_pos (pinned_leakage L i a)
  rw [agree_mean] at ha
  exact ha
end QGCT.Intersection
