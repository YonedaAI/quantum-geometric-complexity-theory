module

public import QGCT.Masking.QueryLocalCoefficient

/-!
# Embedding the original features into raw local data

For odd cycle count take every translate in a tuple equal. With
one auxiliary positive row any positive cycle count suffices by
putting this row into all but one of the slots.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical ComplexOrder

namespace Coherent.PlaceGram

open Witness Fingerprint Leading

variable {n q c : ℕ} {ι : Type*} [Fintype ι]
    {R : BooleanFunction n → ι → BooleanFunction n} {D : Data n q}

def Contains (R : BooleanFunction n → ι → BooleanFunction n) (c : ℕ) :=
  ∀ a : BitString n, ∃ u : Fin c → ι, ∀ f S,
    ∏ i, character (R f (u i)) S = character (translates f a) S

theorem Contains.lower (hc : Contains R c) (h : Realizes R c D)
    (F : Finset (BooleanFunction n)) :
    (matrix F q).rank ≤ (Witness.gram D F).rank := by
  choose u hu using hc
  let i : F × BitString n → F × (Fin c → ι) := fun fa => (fa.1,u fa.2)
  have he : features F q = (columns R c q F).submatrix id i := by
    ext S fa
    exact (hu fa.2 fa.1.val S.val).symm
  rw [matrix,gram_eq,Matrix.rank_self_mul_conjTranspose,he,h.rank]
  exact Matrix.rank_submatrix_le _ _ _
    (ne_top_of_le_ne_top ENat.card_lt_top_of_finite.ne (Matrix.eRank_le_card_width _))

theorem ordinary_contains (ho : Odd c) : Contains (@translates n) c := by
  intro a
  refine ⟨fun _ => a,fun f S => ?_⟩
  rw [prod_const,card_univ,Fintype.card_fin]
  obtain ⟨j,hj⟩ := ho
  rw [hj,pow_succ,pow_mul,show character (translates f a) S^2 = 1 from walsh_sq _ _,
    one_pow,one_mul]

theorem padded_contains (hc : 0 < c) : Contains (@padded n) c := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  intro a
  refine ⟨Fin.cons (some a) (fun _ => none),fun f S => ?_⟩
  rw [Fin.prod_univ_succ]
  simp [padded,zeroTable,character,QGCT.Langlands.Arithmetic.walsh,phaseSign]

end Coherent.PlaceGram

end QGCT.Masking
