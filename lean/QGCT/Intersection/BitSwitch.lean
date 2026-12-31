module

public import QGCT.Intersection.Grid

/-!
# A one-bit disjointness test for Hilbert space valued functions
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

variable [FiniteDimensional 𝕜 H]
variable (f : (I → Bool) → End 𝕜 H) (X : I → Bool → End 𝕜 H) {c r : ℝ}

def score (i : I) := 𝔼 x, tr (f x * X i (x i))

def fluctuation (i : I) (b : Bool) :=
  tr (variation f i b * variation f i b)

omit [FiniteDimensional 𝕜 H] in
theorem pinned_overlap (i : I) :
    score f X i = 𝔼 b, tr (pinned f i b * X i b) := by
  rw [score,pin_average i]
  simp only [Function.update_self,pinned,bary_left,tr_bary]

theorem switch_cost
    (hf : ∀ x, (f x).IsSymmetricProjection) (hd : ∀ i b, (X i b).IsSymmetricProjection)
    (hc : ∀ i b, tr (X i b) = c) (hr : 0 ≤ r)
    (h : ∀ i b x, tr (f (Function.update x i (!b)) * X i b) ≤ δ^2*c) (i : I) (b : Bool) :
    2*r*tr (pinned f i b * X i b) ≤
      2*r*(δ^2*c) + 2*c + r^2*(fluctuation f i b + fluctuation f i (!b)) := by
  have hh : ∀ x, (f x).IsSymmetric := fun x => (hf x).isSymmetric
  have hl := tr_perturb (hd i b) (pinned_symm f hh i b) (bary_symm hh) r
  have hu := tr_perturb (hd i b) (pinned_symm f hh i (!b)) (bary_symm hh) (-r)
  rw [hc] at hl hu
  have hp : tr (pinned f i (!b) * X i b) ≤ δ^2*c := by
    rw [pinned,bary_left,tr_bary]
    exact (expect_le_expect (s:=univ) fun x _ => h i b x).trans_eq (Fintype.expect_const _)
  unfold fluctuation variation
  linarith only [hl,hu,mul_le_mul_of_nonneg_left hp hr]

theorem switch_average
    (hf : ∀ x, (f x).IsSymmetricProjection) (hd : ∀ i b, (X i b).IsSymmetricProjection)
    (hc : ∀ i b, tr (X i b) = c) (hr : 0 ≤ r)
    (h : ∀ i b x, tr (f (Function.update x i (!b)) * X i b) ≤ δ^2*c) (i : I) :
    r*score f X i ≤ (r*δ^2+1)*c + r^2*variance f i := by
  have hu := expect_le_expect (s:=univ) fun b _ => switch_cost f X hf hd hc hr h i b
  have he : (𝔼 b, fluctuation f i (!b)) = 𝔼 b, fluctuation f i b :=
    Fintype.expect_equiv (Equiv.mk (!·) (!·) (by intro b; simp) (by intro b; simp)) (fun b => fluctuation f i (!b)) (fluctuation f i) (fun b => rfl)
  rw [← Finset.mul_expect,expect_add_distrib,Fintype.expect_const,← Finset.mul_expect,
    expect_add_distrib,he,← pinned_overlap] at hu
  change r*score f X i ≤ (r*δ^2+1)*c + r^2*(𝔼 b, fluctuation f i b)
  linarith only [hu]

theorem switch_sum {K : ℝ}
    (hf : ∀ x, (f x).IsSymmetricProjection) (hd : ∀ i b, (X i b).IsSymmetricProjection)
    (hc : ∀ x, tr (f x) = K) (hdc : ∀ i b, tr (X i b) = c) (hr : 0 ≤ r)
    (h : ∀ i b x, tr (f (Function.update x i (!b)) * X i b) ≤ δ^2*c) :
    r*(∑ i, score f X i) ≤ (Fintype.card I:ℝ)*((r*δ^2+1)*c)+r^2*K := by
  have he := Finset.sum_le_sum (s:=univ) fun i _ => switch_average f X hf hd hdc hr h i
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← mul_sum] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (total_variance f hf hc) (sq_nonneg _)))
end QGCT.Intersection
