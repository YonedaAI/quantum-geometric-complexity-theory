module

public import QGCT.Masking.QueryLeadingPower

/-!
# Controlling the whole rank curve

Nested sets of parity features give principal submatrices. After
full rank ceases to be guaranteed, the last guaranteed rank already
captures almost the entire circuit entropy.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

open Witness

variable {K P n p r s q t : ℕ}

theorem rank_mono (F : Finset (BooleanFunction n)) (h : t ≤ q) :
    (matrix F t).rank ≤ (matrix F q).rank := by
  let i : masks n t → masks n q := fun x =>
    ⟨x.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp x.property).2.trans h⟩⟩
  have he : matrix F t = (matrix F q).submatrix i i := by
    rw [matrix,matrix,gram_eq,gram_eq]
    ext S T
    simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    rfl
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _
    (ne_top_of_le_ne_top ENat.card_lt_top_of_finite.ne (Matrix.eRank_le_card_width _))

theorem Interior.rank_floor (h : Interior K p r s) (hk : 4*(P+1) ≤ K)
    (hq : q = quota (2*P+1) p s r) :
    P*(p*s) ≤ (P+1)*((r-buffer p r)*q) := by
  let l := buffer p r
  have hl : 4*(P+1)*l ≤ r := (Nat.mul_le_mul hk (buffer_le p r)).trans h.last
  have hr : l ≤ r := (buffer_le p r).trans h.wr
  have hp := hk.trans h.kp
  have hs : r ≤ s := by have := h.size; omega
  have hv : r*q ≤ p*s := quota_bound (by omega : 0 < 2*P+1) h.band.rpos hq.le
  have hh : (2*P+1)*(p*s) < (2*P+1+1)*r*(q+1) := by
    rw [hq]
    exact Nat.lt_mul_div_succ _ (Nat.mul_pos (Nat.succ_pos _) h.band.rpos)
  linarith only [hh,hv,Nat.mul_le_mul_right q hl,Nat.mul_le_mul_right s hp,
    Nat.mul_le_mul_left (4*(P+1)) hs,
    congrArg (fun i => (P+1)*i*q) (Nat.sub_add_cancel hr)]

theorem Interior.lower_rank (h : Interior K p r s) (hk : 4*(P+1) ≤ K)
    (hl : Sparse (p+r) s (quota (2*P+1) p s r)) (q : ℕ)
    (F : Finset (BooleanFunction (p+r))) (hF : Table.circuits (p+r) s ⊆ F) :
    (matrix F q).rank = #(masks (p+r) q) ∨
      ∃ j, P*(p*s) ≤ (P+1)*j ∧ 2^j ≤ (matrix F q).rank := by
  let t := quota (2*P+1) p s r
  rcases le_total q t with hh|hh
  · exact Or.inl (Entropy.saturated (hl.mono hh).faces hF)
  have hr := h.band.rpos
  have hx : 0 < 2*P+1 := by omega
  have ht : t ≤ 2^(p+buffer p r) :=
    (quota_limit hx hr).trans (broad_capacity hr hx h.upper)
  have hu : buffer p r ≤ r := (buffer_le p r).trans h.wr
  have hm : 2^(r-buffer p r)*t ≤ 2^(p+r) := by
    apply (Nat.mul_le_mul_left _ ht).trans
    rw [← pow_add,show r-buffer p r+(p+buffer p r) = p+r by omega]
  refine Or.inr ⟨_,h.rank_floor hk (show t = _ from rfl),?_⟩
  exact (Table.masks_lower hm).trans
    ((Entropy.saturated hl.faces hF).symm.trans_le (rank_mono _ hh))

end Coherent.Leading

end QGCT.Masking
