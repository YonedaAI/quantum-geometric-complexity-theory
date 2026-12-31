module

public import QGCT.Tomography.Capacity

/-!
# Equal Gram tables identify the two reachable subspaces isometrically
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {J : Type*} (x : J → E) (y : J → F)

def graph := Submodule.span ℂ (Set.range fun i => (x i,y i))

theorem graph_mem (i : J) : (x i,y i) ∈ graph x y := Submodule.subset_span ⟨i,rfl⟩

theorem first : (graph x y).map (LinearMap.fst ℂ E F) =
    Submodule.span ℂ (Set.range x) := by
  rw [graph,Submodule.map_span,← Set.range_comp]
  rfl

variable {x y}

theorem matched (h : gram ℂ x = gram ℂ y) {a b : E × F}
    (ha : a ∈ graph x y) (hb : b ∈ graph x y) :
    ⟪a.1,b.1⟫_ℂ = ⟪a.2,b.2⟫_ℂ := by
  unfold graph at ha hb
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    exact congrArg (fun M => M i j) h
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,h,k]
  | add_right _ _ _ _ _ _ h k => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,h,k]
  | smul_left r _ _ _ _ h => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,h]
  | smul_right r _ _ _ _ h => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,h]

theorem unique_pair (h : gram ℂ x = gram ℂ y) {a b : E × F}
    (ha : a ∈ graph x y) (hb : b ∈ graph x y) (he : a.1 = b.1) : a = b := by
  have hh := (graph x y).sub_mem ha hb
  have hc := matched h hh hh
  rw [Prod.fst_sub,he,sub_self,inner_zero_left,Prod.snd_sub] at hc
  exact Prod.ext he (sub_eq_zero.mp (inner_self_eq_zero.mp hc.symm))

theorem restrict_graph {K : Type*} {u : K → E} {v : K → F} (h : gram ℂ u = gram ℂ v)
    (hsub : graph x y ≤ graph u v) (hc : Submodule.span ℂ (Set.range u) ≤
      Submodule.span ℂ (Set.range x)) : graph u v ≤ graph x y := by
  intro p hp
  have he : p.1 ∈ (graph x y).map (LinearMap.fst ℂ E F) := by
    rw [first]
    apply hc
    rw [← first u v]
    exact ⟨p,hp,rfl⟩
  obtain ⟨q,hq,hq'⟩ := he
  rwa [← unique_pair h (hsub hq) hp hq']

end QGCT.Tomography
