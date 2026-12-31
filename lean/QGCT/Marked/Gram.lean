module

public import QGCT.Marked.Return
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# The rank paid by a marked state

Compare two clocks by the Gram matrices of the states they visit. For
the explicit diagonal clock, a full minor is a weighted Vandermonde.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


open scoped ComplexOrder
open QGCT.Spectral

variable {W Y : Type*} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
  {U : Matrix W W ℂ} {v : W → ℂ} {T : Matrix Y Y ℂ} {w : Y → ℂ}
  {m L : ℕ} {p a : ℕ → ℝ}

def orbit (U : Matrix W W ℂ) (v : W → ℂ) (m : ℕ) : Matrix W (Fin m) ℂ :=
  .of fun i j => (U ^ j.val *ᵥ v) i

theorem forward {i j : ℕ} (hu : Uᴴ * U = 1) (v : W → ℂ) (hij : i ≤ j) :
    star (U ^ i *ᵥ v) ⬝ᵥ (U ^ j *ᵥ v) = value v (U ^ (j-i)) := by
  have he : U ^ j = U ^ i * U ^ (j-i) := by rw [← pow_add,Nat.add_sub_of_le hij]
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,he,← mul_assoc,isometry hu,one_mul]
  rfl

theorem gram (h : Uᴴ * U = 1) (v : W → ℂ) {i j : Fin m} (hij : i ≤ j) :
    ((orbit U v m)ᴴ * orbit U v m) i j = value v (U ^ (j.val-i.val)) := by
  exact forward h v hij

theorem ranks (hu : Uᴴ * U = 1) (ht : Tᴴ * T = 1)
    (he : ∀ i, i < m → value v (U ^ i) = value w (T ^ i)) :
    (orbit U v m).rank = (orbit T w m).rank := by
  rw [← rank_conjTranspose_mul_self,← rank_conjTranspose_mul_self (orbit T w m)]
  congr 1
  have hs (i j : Fin m) (hij : i ≤ j) :
      ((orbit U v m)ᴴ * orbit U v m) i j = ((orbit T w m)ᴴ * orbit T w m) i j := by
    rw [gram hu v hij,gram ht w hij]
    exact he _ (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)
  ext i j
  rcases le_total i j with h|h
  · exact hs i j h
  have hh := congrArg star (hs j i h)
  simpa only [← conjTranspose_apply,conjTranspose_mul,conjTranspose_conjTranspose] using hh

theorem independent (h : Data p a) (ha : ∀ i, a i < 1) (hp : ∃ i, 0 < p i)
    (hL : 0 < L) (hm : m ≤ 2*L) :
    (orbit (clock (2*L)) (state p a L) m).rank = m := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show
    Fintype.card (Fin m) ≤ Fintype.card (Modes (2*L)) by rw [Fintype.card_fin,size (by omega)]; exact hm)
  let B := orbit (clock (2*L)) (state p a L) m
  let u : Fin m → ℂ := fun i => state p a L (e i)
  let z : Fin m → ℂ := fun i => (e i).val
  have he : B.submatrix e id = diagonal u * vandermonde z := by
    ext i j
    simp only [B,orbit,submatrix_apply,id,Matrix.of_apply,clock,diagonal_pow,mulVec_diagonal,
      Pi.pow_apply,diagonal_mul,vandermonde_apply,u,z,mul_comm]
  have hd : (B.submatrix e id).det ≠ 0 := by
    rw [he,det_mul,det_diagonal]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ?_) (det_vandermonde_ne_zero_iff.mpr
      (Subtype.val_injective.comp e.injective))
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mixture_pos h ha hL hp (e i))).ne'
  have hb := B.rank_submatrix_le_of_finite_width e id
  rw [rank_of_det_ne_zero hd,Fintype.card_fin] at hb
  exact le_antisymm (B.rank_le_card_width.trans_eq (Fintype.card_fin _)) hb

end QGCT.Marked
