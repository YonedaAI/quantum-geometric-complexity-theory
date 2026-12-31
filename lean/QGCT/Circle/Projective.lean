module

public import QGCT.Circle.Robust

/-!
# A two-sided interpolation filter

Use both orientations (xᵢ : 1) and (1 : xᵢ) as points of the projective
line. This keeps zero rates without any division by zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


variable {r : ℕ} {x : Fin r → ℂ}

def first (x : Fin r → ℂ) := Sum.elim x (fun _ : Fin r => (1:ℂ))
def last (x : Fin r → ℂ) := Sum.elim (fun _ : Fin r => (1:ℂ)) x

theorem different (hi : Function.Injective x) (hx : ∀ i, ‖x i‖ < 1) :
    ∀ i j, i ≠ j → first x j * last x i - first x i * last x j ≠ 0 := by
  have hd (i j) : x i * x j ≠ 1 := by
    have hh : ‖x i * x j‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hx _).le).trans_lt (hx _)
    rintro h
    rw [h,norm_one] at hh
    exact lt_irrefl _ hh
  rintro (i|i) (j|j) hij
  · simp [first,last,sub_ne_zero,hi.eq_iff,Ne.symm (show i ≠ j from by simpa using hij)]
  · simpa [first,last,sub_ne_zero] using (hd i j).symm
  · simpa [first,last,sub_ne_zero] using hd j i
  · simp [first,last,sub_ne_zero,hi.eq_iff,show i ≠ j from by simpa using hij]

theorem projective (hi : Function.Injective x) (hx : ∀ i, ‖x i‖ < 1)
    (y : Fin r ⊕ Fin r → ℂ) :
    ∃ f : Fin (2*r) → ℂ, ∀ i,
      (∑ j, first x i ^ j.val * last x i ^ j.rev.val * f j) = y i := by
  let e : Fin (2*r) ≃ Fin r ⊕ Fin r := (Fintype.equivFinOfCardEq (by simp [two_mul])).symm
  let B := projVandermonde (first x ∘ e) (last x ∘ e)
  have hb : IsUnit B.det := by
    unfold B
    rw [isUnit_iff_ne_zero,det_projVandermonde]
    exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
      different hi hx _ _ (e.injective.ne (mem_Ioi.mp hj).ne)
  refine ⟨B⁻¹ *ᵥ (y ∘ e),fun i => ?_⟩
  obtain ⟨k,rfl⟩ := e.surjective i
  change (B *ᵥ (B⁻¹ *ᵥ (y ∘ e))) k = _
  rw [mulVec_mulVec,mul_nonsing_inv _ hb,one_mulVec]
  rfl

theorem directions (hi : Function.Injective x) (hx : ∀ i, ‖x i‖ < 1) (i : Fin r) (A : ℂ) :
    ∃ f : Fin (2*r) → ℂ,
      (∀ j, (∑ k, x j ^ k.val * f k) = if j = i then A else 0) ∧
      (∀ j, (∑ k, x j ^ k.rev.val * f k) = 0) := by
  obtain ⟨f,hf⟩ := projective hi hx
    (Sum.elim (fun j => if j = i then A else 0) (fun _ => 0))
  refine ⟨f,fun j => ?_,fun j => ?_⟩
  · simpa [first,last] using hf (.inl j)
  · simpa [first,last] using hf (.inr j)

end QGCT.Circle
