module

public import QGCT.Contextual.Model

/-!
# Realization of unit coverage tests by commuting projections

The active coordinate for test i survives precisely when the event
contains the support of that test. This realizes the count of failed
tests as an exact projector charge.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Module Finset

namespace QGCT.Contextual

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Coordinate projection onto the indices satisfying a. -/
def mask (a : I → Prop) : End ℝ (EuclideanSpace ℝ I) where
  toFun x := WithLp.toLp 2 (fun i => if a i then x i else 0)
  map_add' x y := by
    ext i
    by_cases h : a i <;> simp [h]
  map_smul' c x := by
    ext i
    by_cases h : a i <;> simp [h]

omit [Fintype I] in
@[simp] lemma mask_at (a : I → Prop) (x : EuclideanSpace ℝ I) (i) :
    mask a x i = if a i then x i else 0 := rfl

lemma mask_proj (a : I → Prop) : (mask a).IsSymmetricProjection where
  isIdempotentElem := by
    change mask a * mask a = mask a
    ext x i
    by_cases h : a i <;> simp [h]
  isSymmetric x y := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    by_cases h : a i <;> simp [h]

theorem mask_rank (a : I → Prop) :
    finrank ℝ (LinearMap.range (mask a)) = (univ.filter a).card := by
  have h := (LinearMap.IsIdempotentElem.isProj_range (mask a) (mask_proj a).isIdempotentElem).trace
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun I ℝ)] at h
  have he (i : I) : inner ℝ (EuclideanSpace.basisFun I ℝ i)
      (mask a (EuclideanSpace.basisFun I ℝ i)) = if a i then 1 else 0 := by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  simp only [he, sum_boole] at h
  exact_mod_cast h.symm

variable (A : I → Pool n)

def diagonal : ProjectiveLift (BooleanFunction n) ℝ (EuclideanSpace ℝ I) 0 where
  obs s := mask (fun i => (A i)ᶜ ⊆ s)
  project _ := mask_proj _
  nonneg := le_rfl
  defect s t x := by
    have he : mask (fun i => (A i)ᶜ ⊆ s ∩ t) x =
        mask (fun i => (A i)ᶜ ⊆ s) (mask (fun i => (A i)ᶜ ⊆ t) x) := by
      ext i
      by_cases hs : (A i)ᶜ ⊆ s <;> by_cases ht : (A i)ᶜ ⊆ t <;>
        simp [Set.subset_inter_iff, hs, ht]
    rw [he, sub_self, norm_zero, zero_mul]

theorem diagonal_charge (s : Pool n) :
    (diagonal A).charge s = (univ.filter fun i => ¬ s ⊆ A i).card := by
  have ht : (diagonal A).rank Set.univ = Fintype.card I := by
    exact (mask_rank (fun i => (A i)ᶜ ⊆ Set.univ)).trans (by simp)
  have hs : (diagonal A).rank sᶜ = (univ.filter fun i => s ⊆ A i).card := by
    refine (mask_rank (fun i => (A i)ᶜ ⊆ sᶜ)).trans ?_
    congr 1
    ext i
    simp
  rw [ProjectiveLift.charge, ht, hs]
  have h := card_filter_add_card_filter_not (s := univ) (fun i => s ⊆ A i)
  rw [card_univ] at h
  omega

theorem diagonal_step (s : Pool n) (f : BooleanFunction n) :
    (diagonal A).charge (insert f s) = (diagonal A).charge s +
      (univ.filter fun i => s ⊆ A i ∧ f ∉ A i).card := by
  let u := univ.filter fun i => ¬ s ⊆ A i
  let v := univ.filter fun i => s ⊆ A i ∧ f ∉ A i
  have he : (univ.filter fun i => ¬ insert f s ⊆ A i) = u ∪ v := by
    ext i
    simp only [mem_union,mem_filter,mem_univ,Set.insert_subset_iff,u,v]
    tauto
  have hd : Disjoint u v := by
    exact disjoint_left.mpr fun i hi hi' => (mem_filter.mp hi).2 (mem_filter.mp hi').2.1
  rw [diagonal_charge, diagonal_charge, he, card_union_of_disjoint hd]

end QGCT.Contextual
