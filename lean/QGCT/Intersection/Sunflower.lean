module

public import QGCT.Intersection.Cone

/-!
# A rank inequality for approximate measurements on a sunflower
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

variable {X : Type*} [FiniteDimensional 𝕜 H] (L : ProjectiveLift X 𝕜 H δ)

omit [DecidableEq I] in
theorem sunflower [Nonempty I] {T D : Set X} (F : I → Set X)
    (ht : ∀ i, F i ⊆ T) (hd : ∀ i j, i ≠ j → F i ∩ F j = D)
    (hg : 1+((Fintype.card I:ℝ)-1)*δ < Fintype.card I * (1-δ^2)) :
    (∑ i, L.rank (F i)) + L.rank T ≤ Fintype.card I * L.rank T + L.rank D := by
  classical
  refine Background.cone_rank (fun i => L.obs (F i)) (L.obs T) (L.obs D)
    (fun _ => L.project _) (L.project _) (L.project _) L.nonneg ?_ (fun i => L.gap (ht i)) hg
  intro i j hij
  rw [← hd i j hij]
  exact L.defect _ _

omit [DecidableEq I] in
theorem sunflower_obstruction [Nonempty I] {T D : Set X} (F : I → Set X)
    (ht : ∀ i, F i ⊆ T) (hd : ∀ i j, i ≠ j → F i ∩ F j = D)
    (hc : L.rank D < L.rank T) (hf : ∀ i, L.rank (F i) = L.rank T) :
    Fintype.card I * (1-δ^2) ≤ 1+((Fintype.card I:ℝ)-1)*δ := by
  by_contra! hg
  have hh := sunflower L F ht hd hg
  simp only [hf,sum_const,card_univ,smul_eq_mul] at hh
  omega

theorem padded [Fintype X] [Nonempty X] (hc : L.rank ∅ < L.rank .univ)
    (hf : ∀ i, L.rank {i} = L.rank .univ) :
    Fintype.card X * (1-δ^2) ≤ 1+((Fintype.card X:ℝ)-1)*δ := by
  refine sunflower_obstruction L (fun i : X => {i}) (fun _ => Set.subset_univ _) ?_ hc hf
  intro i j hij
  exact Set.eq_empty_of_forall_notMem (by
    rintro x ⟨hi,hj⟩
    exact hij ((Set.mem_singleton_iff.mp hi).symm.trans (Set.mem_singleton_iff.mp hj)))

theorem padded_threshold
    (all_sizes : ∀ n : ℕ, 0 < n → (n:ℝ)*(1-δ^2) ≤ 1+((n:ℝ)-1)*δ) (hp : 0 ≤ δ) :
    (Real.sqrt 5-1)/2 ≤ δ := by
  have hm : 1-δ^2-δ ≤ 0 := by
    by_contra! h
    obtain ⟨k,hk⟩ := exists_nat_gt ((1-δ)/(1-δ^2-δ))
    have hk' := (div_lt_iff₀ h).mp hk
    have he := all_sizes (k+1) (by omega)
    rw [Nat.cast_add,Nat.cast_one] at he
    linarith only [hk',he,h]
  have hh := Real.sqrt_nonneg (5:ℝ)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
end QGCT.Intersection
