module

public import QGCT.Masking.NoiseExpand

/-!
# A prescribed set of negative entries needs at most its cardinality in factors

In a shortest representation all subproducts are distinct on the
prescribed entries. A collision would allow deletion of the symmetric
difference without changing the required signs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {I X : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem sign_product_sq (f : I → ℤ) (hf : ∀ i, f i * f i = 1) (S : Finset I) :
    (∏ i ∈ S, f i) * ∏ i ∈ S, f i = 1 := by
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => hf i

theorem sign_product_symm (f : I → ℤ) (hf : ∀ i, f i * f i = 1) (A C : Finset I) :
    ∏ i ∈ (A ∪ C) \ (A ∩ C), f i = (∏ i ∈ A, f i) * ∏ i ∈ C, f i := by
  have hh : A ∩ C ⊆ A ∪ C := inter_subset_left.trans subset_union_left
  rw [← prod_union_inter,← prod_sdiff hh,mul_assoc,sign_product_sq f hf,mul_one]

theorem compress [Fintype I] (f : I → X → ℤ) (hs : ∀ i x, f i x * f i x = 1)
    (L : Finset X) (hL : ∀ x ∈ L, ∏ i, f i x = -1) :
    ∃ B : Finset I, #B ≤ #L ∧ ∀ x ∈ L, ∏ i ∈ B, f i x = -1 := by
  classical
  let U := univ.filter fun B : Finset I => ∀ x ∈ L, ∏ i ∈ B, f i x = -1
  have hu : univ ∈ U := mem_filter.mpr ⟨mem_univ _,hL⟩
  obtain ⟨B,hb,hm⟩ := exists_min_image U card ⟨univ,hu⟩
  have he := (mem_filter.mp hb).2
  let obs := fun A : Finset I => fun x : L => decide (∏ i ∈ A, f i x.val = 1)
  have hi : Set.InjOn obs ↑B.powerset := by
    intro A hA C hC heq
    let D := (A ∪ C) \ (A ∩ C)
    have hd : D ⊆ B :=
      sdiff_subset.trans (union_subset (mem_powerset.mp hA) (mem_powerset.mp hC))
    have hz (x) (hx : x ∈ L) : ∏ i ∈ D, f i x = 1 := by
      have ht := congrFun heq ⟨x,hx⟩
      simp only [obs,decide_eq_decide] at ht
      unfold D
      rw [sign_product_symm _ (fun i => hs i x)]
      have hsign (W) := sq_eq_one_iff.mp (show (∏ i ∈ W, f i x)^2 = 1 from by
        rw [sq,sign_product_sq _ (fun i => hs i x)])
      rcases hsign A with ha|ha <;> rcases hsign C with hc|hc <;>
        simp [ha,hc] at ht ⊢
    have hh : B \ D ∈ U := by
      refine mem_filter.mpr ⟨mem_univ _,fun x hx => ?_⟩
      have h' := he _ hx
      rw [← prod_sdiff hd,hz x hx,mul_one] at h'
      exact h'
    have hc := hm _ hh
    have hzero : D = ∅ := card_eq_zero.mp (by
      have := card_sdiff_add_card_eq_card hd
      omega)
    have hsub : A ∪ C ⊆ A ∩ C := sdiff_eq_empty_iff_subset.mp hzero
    exact Subset.antisymm
      ((subset_union_left.trans hsub).trans inter_subset_right)
      ((subset_union_right.trans hsub).trans inter_subset_left)
  have hc := (card_image_iff.mpr hi).ge.trans (card_le_univ _)
  simp only [card_powerset,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hc
  exact ⟨B,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc,he⟩

variable {n : ℕ} {s : BitString n → ℤ}

theorem prescribe (hs : ∀ x, s x * s x = 1) (hn : ∃ x, s x ≠ 1)
    (L : Finset (BitString n)) :
    ∃ m ≤ #L, ∃ xs : Fin m → BitString n, ∀ a ∈ L, experiment s xs a = -1 := by
  obtain ⟨m,xs,hx⟩ := generate hs hn
  obtain ⟨B,hb,he⟩ := compress (fun i a => s (shift a (xs i))) (fun _ _ => hs _) L
    (fun a _ => hx a)
  refine ⟨#B,hb,fun i => xs (B.equivFin.symm i).val,fun a ha => ?_⟩
  rw [← he a ha,← prod_coe_sort]
  apply Fintype.prod_equiv B.equivFin.symm
  intro i
  rfl

end Noise

end QGCT.Masking
