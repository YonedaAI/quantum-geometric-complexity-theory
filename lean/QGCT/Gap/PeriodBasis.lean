module

public import QGCT.Gap.PeriodSupport
public import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# One nonsingular subsystem determines both optima

Extend the independent positive support of the dual weights
to a basis among tight primal rows. The selected matrix and
its transpose determine the primal and dual solutions.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Submodule

variable {A : ι → κ → ℝ} {d : ι → ℝ} {x : κ → ℝ}

variable {c : κ → ℝ} {y : ι → ℝ}

structure Pairing (A : ι → κ → ℝ) (d : ι → ℝ) (c x : κ → ℝ) (y : ι → ℝ) : Prop where
  feasible : Feasible A d x
  pos : ∀ i, 0 ≤ y i
  total : mix A y = c
  active : live y ⊆ tight A d x

theorem dual_gap (A : ι → κ → ℝ) (d : ι → ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    ∑ i, y i * slack A d x i = mix A y ⬝ᵥ x - y ⬝ᵥ d := by
  simp only [slack,mul_sub,sum_sub_distrib,mix,sum_dotProduct,smul_dotProduct,smul_eq_mul]
  rfl

theorem Pairing.equal (h : Pairing A d c x y) : c ⬝ᵥ x = y ⬝ᵥ d := by
  rw [← h.total,← sub_eq_zero,← dual_gap]
  refine sum_eq_zero fun i _ => ?_
  rcases eq_or_ne (y i) 0 with he|he
  · rw [he,zero_mul]
  rw [(mem_tight i).mp (h.active ((mem_live i).mpr he)),mul_zero]

theorem paired (hx : Feasible A d x) (hy : ∀ i, 0 ≤ y i) (hm : mix A y = c)
    (he : c ⬝ᵥ x = y ⬝ᵥ d) : Pairing A d c x y := by
  refine ⟨hx,hy,hm,?_⟩
  have hs := dual_gap A d x y
  rw [hm,he,sub_self] at hs
  intro i hi
  have hp := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hy i) (hx i))).mp hs i
    (mem_univ i)
  exact (mem_tight i).mpr ((mul_eq_zero.mp hp).resolve_left ((mem_live i).mp hi))

def selected (A : ι → κ → ℝ) (f : κ ↪ ι) : Matrix κ κ ℝ :=
  Matrix.of fun i => A (f i)

theorem complete {s t : Set ι} (h : LinearIndepOn ℝ A s) (hs : s ⊆ t)
    (ht : span ℝ (A '' t) = ⊤) :
    ∃ f : κ ↪ ι, s ⊆ Set.range f ∧ Set.range f ⊆ t ∧ (selected A f).det ≠ 0 := by
  let S := h.extend hs
  have hu : LinearIndependent ℝ (fun i : S => A i.val) := h.linearIndepOn_extend hs
  have hv : span ℝ (Set.range fun i : S => A i.val) = ⊤ := by
    rw [← Set.image_eq_range]
    exact (h.span_image_extend_eq_span_image hs).trans ht
  let B := Module.Basis.mk hu hv.ge
  have hc := Module.finrank_eq_card_basis B
  rw [Module.finrank_pi] at hc
  let e : κ ≃ S := Fintype.equivOfCardEq hc
  let f : κ ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : Set.range f = S := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).property
    intro hi
    exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨f,hf.symm ▸ h.subset_extend hs,hf.symm ▸ h.extend_subset hs,?_⟩
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.linearIndependent_row_iff.mp
  exact hu.comp e e.injective

theorem Pairing.basis (h : Pairing A d c x y) (ha : Separates A) :
    ∃ x' y', ∃ f : κ ↪ ι, Pairing A d c x' y' ∧ (selected A f).det ≠ 0 ∧
      (selected A f) *ᵥ x' = d ∘ f ∧ (selected A f)ᵀ *ᵥ (y' ∘ f) = c ∧
      (∀ i, y' i ≠ 0 → i ∈ Set.range f) ∧ tight A d x ⊆ tight A d x' ∧ live y' ⊆ live y := by
  obtain ⟨z,hz,hs,hf⟩ := corner ha h.feasible
  obtain ⟨w,hw,hm,hsub,hind⟩ := independent A h.pos
  have ht := hsub.trans (h.active.trans hs)
  obtain ⟨f,h₁,h₂,h₃⟩ := complete hind (Finset.coe_subset.mpr ht) hf
  have he (i) (hi : w i ≠ 0) : i ∈ Set.range f := h₁ ((mem_live i).mpr hi)
  refine ⟨z,w,f,⟨hz,hw,hm.trans h.total,ht⟩,h₃,?_,?_,he,hs,hsub⟩
  · funext i
    exact sub_eq_zero.mp ((mem_tight (A:=A) (x:=z) (d:=d) (f i)).mp (h₂ ⟨i,rfl⟩))
  rw [mulVec_transpose,vecMul_eq_sum,← h.total,← hm]
  unfold mix
  change (∑ i, w (f i) • A (f i)) = _
  rw [← sum_map univ f (fun i => w i • A i)]
  refine sum_subset (subset_univ _) ?_
  intro i _ hn
  have hu : w i = 0 := by
    by_contra hp
    obtain ⟨j,rfl⟩ := he i hp
    exact hn (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
  rw [hu,zero_smul]

end QGCT.Gap.Cover.Determinants
