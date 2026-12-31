module

public import QGCT.Ensemble.Anchor

/-!
# Uniform limits have one of seventy-two allowable endpoint values
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing

variable {I : Type*} {t : I → ℝ} {i j : I} {f g : I → Spin}
variable {r a b : ℝ}
variable {A B : Spin}

theorem Uniform.fixed (ht : ∀ i, |t i| < 1) (hf : Uniform t f) :
    ∃ A ∈ reach tick (reflect 0), ∀ ε : ℝ, 0 < ε →
      ∃ g, Anchored t g A ∧ ∀ i, ‖g i - f i‖ < ε := by
  choose g hg he using fun n : ℕ => hf (1/((n:ℝ)+1)) (by positivity)
  choose a ha using fun n => word_anchor ht (hg n)
  let X := reach tick (reflect 0)
  let : Finite X := finite_zero
  let F : ℕ → X := fun n => ⟨a n,(ha n).endpoint⟩
  obtain ⟨A,hA⟩ := Finite.exists_infinite_fiber F
  have hi : (F ⁻¹' {A}).Infinite := Set.infinite_coe_iff.mp hA
  refine ⟨A,A.property,?_⟩
  intro ε hε
  have hn := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.eventually (gt_mem_nhds hε))
  obtain ⟨n,hFn,hn⟩ := hi.exists_gt N
  have heq : a n = A.val := congrArg Subtype.val (show F n = A from hFn)
  exact ⟨g n,heq ▸ ha n,fun i => (he n i).trans (hN n hn.le)⟩

theorem Uniform.anchor (ht : ∀ i, |t i| < 1) (hf : Uniform t f) :
    ∃ A ∈ reach tick (reflect 0), (∀ i, (f i).det = A.det) ∧ AtZero t f A := by
  obtain ⟨A,hA,h⟩ := hf.fixed ht
  refine ⟨A,hA,?_,?_⟩
  · intro i
    have hc : Continuous (fun B : Spin => B.det) := continuous_id.matrix_det
    have hs : IsClosed {B : Spin | B.det = A.det} := isClosed_eq hc continuous_const
    have hm : f i ∈ closure {B : Spin | B.det = A.det} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨g,hg,he⟩ := h ε hε
      exact ⟨g i,hg.determinant i,by rw [dist_comm,dist_eq_norm]; exact he i⟩
    rwa [hs.closure_eq] at hm
  intro ε hε
  obtain ⟨g,hg,he⟩ := h _ (half_pos hε)
  obtain ⟨r,hr,hg'⟩ := hg.steady _ (half_pos hε)
  refine ⟨r,hr,?_⟩
  intro i hi
  have hh := he i
  rw [norm_sub_rev] at hh
  exact (norm_sub_le_norm_sub_add_norm_sub (f i) (g i) A).trans_lt
    (by linarith [hg' i hi])

end QGCT.Ensemble
